import TriangleMoments.Signal.CancelEnvelope
import TriangleMoments.Signal.BandBase

namespace TriangleMoments

/-! Low-order data differences. The real part of a product uses the sum
of the two frequencies. The first differences produce four translates. -/

noncomputable section
namespace FourierBand
namespace CancelData
open Cancellation Finset

variable {N L K t u v l m : ℕ} {A : ℝ} {τ : ℂ} {g : ℤ → ℝ}
  {s : Finset ℕ} {σ : ℕ → ℝ}

/-- The complex bilinear form whose real part gives the data difference. -/
def form (N t k : ℕ) (f h : ℤ → ℂ) : ℂ :=
  ∑ i ∈ Icc (1:ℤ) ((N:ℤ)-k), ((midpoint N k i ^ t : ℝ) : ℂ) * (f i * h (i+k))

def shift (u : ℕ) (f : ℤ → ℂ) (x : ℤ) : ℂ := f (x-u)

lemma form_real (N t k : ℕ) (f : ℤ → ℂ) :
    Moments.data N (fun i => (f i).re) t k -
      Moments.data N (fun i => (f i).im) t k = (form N t k f f).re / N := by
  rw [Moments.data, Moments.data, ← sub_div, ← sum_sub_distrib, form,
    Complex.re_sum]
  congr 1
  refine sum_nbij' (fun i : ℕ => (i:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Moments.diag, mem_Icc] at *
    omega
  · intro i hi
    simp only [Moments.diag, mem_Icc] at *
    omega
  · intro i _
    exact Int.toNat_natCast _
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro i _
    rw [Complex.re_ofReal_mul, Complex.mul_re, Nat.cast_add]
    simp only [Moments.midpoint, Cancellation.midpoint, Int.cast_natCast]
    ring

lemma phase_plus (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma tone_shift (N l m k u v : ℕ) (i : ℤ) :
    tone N l (i-u) * tone N m (i+k-v) =
      phase (((m:ℝ)*(k-v:ℝ) - l*u)/N) * phase (((l:ℝ)+m)/N) ^ i := by
  rw [tone, tone, phase_zpow, ← phase_plus, ← phase_plus]
  congr 1
  push_cast
  ring

lemma form_carrier {D : ℝ} {r : ℕ} (hg : Envelope g D N r) (hv : v ≤ 1)
    (A : ℝ) (τ : ℂ) (l m t k u : ℕ) :
    form N t k (shift u (carrier N A τ g l)) (shift v (carrier N A τ g m)) =
      τ^2 * amp N A l * amp N A m * phase (((m:ℝ)*(k-v:ℝ) - l*u)/N) *
        wave (phase (((l:ℝ)+m)/N)) (term g N k u v t) := by
  rw [form, hg.diagonal hv, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [term_val, shift, shift, carrier, carrier, Cancellation.midpoint, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  have e := tone_shift N l m k u v i
  linear_combination (τ^2 * (g (i-u):ℂ) * g (i+k-v) * amp N A l * amp N A m *
      (((2*(i:ℝ)+k)/(2*N):ℝ):ℂ)^t) * e

lemma carrier_estimate (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hA : 0 ≤ A) (hτ : ‖τ‖ = 1) (hg : Profile g N (radius N L) (L/18))
    (hl : l ∈ Icc L K) (hm : m ∈ Icc L K) (ht : 4*t ≤ L) (hv : v ≤ 1) (k u : ℕ) :
    ‖form N t k (shift u (carrier N A τ g l)) (shift v (carrier N A τ g m))‖ ≤
       amp N A l * amp N A m * (N * ((9:ℝ)/32)^(L/18)) := by
  rw [mem_Icc] at hl hm
  have ha : ∀ j, 0 ≤ amp N A j := by intro j; unfold amp; positivity
  rw [form_carrier hg.toEnvelope hv]
  simp only [norm_mul, norm_pow, hτ, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ha _), phase_norm, mul_one]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha l) (ha m))
  apply hg.toEnvelope.band (by omega) (L := (L:ℝ)) (by positivity) _ _ _ _ hv
  · exact_mod_cast (radius_bounds hL hLN).1
  · exact_mod_cast ht
  · exact_mod_cast (show 2*L ≤ l+m by omega)
  · exact_mod_cast (show 2*(l+m) ≤ N by omega)

lemma form_primitive (N t k u v : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ)
    (s : Finset ℕ) (σ : ℕ → ℝ) :
    form N t k (shift u (primitive N A τ g s σ)) (shift v (primitive N A τ g s σ)) =
      ∑ l ∈ s, ∑ m ∈ s, (σ l:ℂ) * σ m *
        form N t k (shift u (carrier N A τ g l)) (shift v (carrier N A τ g m)) := by
  simp only [form, shift, primitive, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro i _
  ring

lemma primitive_estimate (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18))
    (ht : 4*t ≤ L) (hv : v ≤ 1) (k u : ℕ) :
    ‖form N t k (shift u (primitive N A τ g s σ)) (shift v (primitive N A τ g s σ))‖ ≤
      (∑ j ∈ s, |σ j| * amp N A j)^2 * (N * ((9:ℝ)/32)^(L/18)) := by
  rw [form_primitive, sq, sum_mul_sum]
  simp only [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m hm
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left
    (carrier_estimate hN hL hLN hK hA hτ hg (hs hl) (hs hm) ht hv k u)
    (by positivity : 0 ≤ |σ l| * |σ m|)).trans_eq
  ring

lemma form_diff (N t k : ℕ) (f : ℤ → ℂ) :
    form N t k (fun x => f x - f (x-1)) (fun x => f x - f (x-1)) =
      (form N t k (shift 0 f) (shift 0 f) - form N t k (shift 0 f) (shift 1 f)) -
      (form N t k (shift 1 f) (shift 0 f) - form N t k (shift 1 f) (shift 1 f)) := by
  simp only [form, shift, Nat.cast_zero, sub_zero, Nat.cast_one, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma signal_estimate (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18))
    (ht : 4*t ≤ L) (k : ℕ) :
    ‖form N t k (signal N A τ g s σ) (signal N A τ g s σ)‖ ≤
      4 * ((∑ j ∈ s, |σ j| * amp N A j)^2 * (N * ((9:ℝ)/32)^(L/18))) := by
  have he := funext (signal_diff N A τ g s σ)
  rw [he, form_diff]
  have H0 := primitive_estimate hN hL hLN hK hs hA hτ hg (σ:=σ) ht (v := 0) (by decide) k
  have H1 := primitive_estimate hN hL hLN hK hs hA hτ hg (σ:=σ) ht (v := 1) le_rfl k
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (H0 0) (H1 0)))
      ((norm_sub_le _ _).trans (add_le_add (H0 1) (H1 1))))).trans_eq (by ring)

theorem low (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18))
    (ht : 4*t ≤ L) (k : ℕ) :
    |Moments.data N (aRe N A τ g s σ) t k -
      Moments.data N (aIm N A τ g s σ) t k| ≤
      8 * (∑ j ∈ s, |σ j| * amp N A j)^2 * ((9:ℝ)/32)^(L/18) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold aRe aIm
  rw [form_real, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply ((Complex.abs_re_le_norm _).trans
    (signal_estimate hN hL hLN hK hs hA hτ hg (σ:=σ) ht k)).trans
  calc
    _ = 4 * (∑ j ∈ s, |σ j| * amp N A j)^2 * ((9:ℝ)/32)^(L/18) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        (le_refl _)
        (by positivity) (by positivity)) hn.le

end CancelData
end FourierBand
end

end TriangleMoments
