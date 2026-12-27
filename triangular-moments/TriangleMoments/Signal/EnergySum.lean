import TriangleMoments.Signal.BandBase

namespace TriangleMoments

/-! An integrable majorant for the band energy. With B = N/h ≥ 1,
min(1,l/B) ≤ 2l/(l+B), and the squared decay telescopes. -/
noncomputable section
namespace FourierBand
open Finset

variable {N L K h l : ℕ} {A : ℝ} {s : Finset ℕ}

private lemma slice_energy (hN : 0 < N) (hh : 1 ≤ h) (hu : h ≤ N)
    (hl : 1 ≤ l) (A : ℝ) :
    (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 ≤
      4*A^2*N * (1/((l:ℝ)+N/(h:ℝ)-1) - 1/((l:ℝ)+N/(h:ℝ))) := by
  let B := (N:ℝ)/h
  let m := min 1 ((l:ℝ)*h/N)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn : (0:ℝ) < N := by positivity
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlp : (0:ℝ) < l := by linarith
  have hb : 1 ≤ B := by
    rw [show B = (N:ℝ)/h from rfl, le_div_iff₀ hp, one_mul]
    exact_mod_cast hu
  have hmu : m*((l:ℝ)+B) ≤ 2*l := by
    have ha : m*l ≤ (l:ℝ) := mul_le_of_le_one_left hlp.le (min_le_left _ _)
    have hc : m*B ≤ (l:ℝ) := by
      calc
        _ ≤ ((l:ℝ)*h/N)*B := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = _ := by unfold B; field_simp
    rw [mul_add]
    linarith only [ha,hc]
  have h1 : 0 < (l:ℝ)+B-1 := by linarith
  have h2 : 0 < (l:ℝ)+B := by linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have he : m^2/(l:ℝ)^2 ≤ 4 / (((l:ℝ)+B-1)*((l:ℝ)+B)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (mul_nonneg hm h2.le) hmu 2
    nlinarith only [hsq, mul_nonneg (sq_nonneg m) h2.le]
  calc
    _ = A^2*N*(m^2/(l:ℝ)^2) := by
      rw [amp, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      unfold m
      ring
    _ ≤ A^2*N*(4 / (((l:ℝ)+B-1)*((l:ℝ)+B))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 4*A^2*N*(1/((l:ℝ)+B-1)-1/((l:ℝ)+B)) := by
      field_simp
      ring
    _ = _ := rfl

private lemma sum_bound (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hh : 1 ≤ h) (hu : h ≤ N) (A : ℝ) :
    (∑ l ∈ s, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2) ≤
      4*A^2*N * (1 / ((L:ℝ)+N/(h:ℝ)-1)) := by
  let B := (N:ℝ)/h
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hN : 0 < N := by omega
  have hb : 0 < B := by unfold B; positivity
  have hsub : s ⊆ Icc L N := by
    intro l hl
    have := mem_Icc.mp (hs hl)
    exact mem_Icc.mpr (by omega)
  have htel :
      (∑ l ∈ Icc L N, (1/((l:ℝ)+B-1) - 1/((l:ℝ)+B))) =
        1/((L:ℝ)+B-1) - 1/((N:ℝ)+B) := by
    have ht := sum_Icc_sub hLN (fun i : ℕ => -(1/((i:ℝ)+B-1)))
    simp only [Nat.cast_add, Nat.cast_one,
      show ∀ x : ℝ, x+1+B-1=x+B from fun _ => by ring,
      neg_sub_neg] at ht
    exact ht
  calc
    _ ≤ ∑ l ∈ Icc L N, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ l ∈ Icc L N, 4*A^2*N * (1/((l:ℝ)+B-1) - 1/((l:ℝ)+B)) :=
      sum_le_sum fun l hl => slice_energy hN hh hu (hL.trans (mem_Icc.mp hl).1) A
    _ ≤ _ := by
      rw [← mul_sum, htel]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

private lemma budget {n l b : ℝ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hb : 1 ≤ b)
    (hroot : n ≤ l^2) (hlog : (Real.log n)^4 ≤ l) :
    b*(Real.log n)^2 ≤ 16*(l+b-1)*(Real.log (2*b))^2 := by
  have hp : 0 < b := by linarith
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*b by linarith)
  have hg := Windows.lo_log2.trans he
  rcases le_total l (b^2) with h|h
  · have hr : n ≤ (2*b)^4 := by
      calc
        _ ≤ (b^2)^2 := hroot.trans (pow_le_pow_left₀ (by linarith) h 2)
        _ = b^4 := by ring
        _ ≤ _ := by gcongr; linarith
    have ht := Real.log_le_log (zero_lt_one.trans_le hn) hr
    rw [Real.log_pow, Nat.cast_ofNat] at ht
    have hh := pow_le_pow_left₀ (Real.log_nonneg hn) ht 2
    calc
      _ ≤ (l+b-1)*(4*Real.log (2*b))^2 :=
        mul_le_mul (by linarith) hh (sq_nonneg _) (by linarith)
      _ = _ := by ring
  · have h₁ : b*(Real.log n)^2 ≤ l := by
      nlinarith only [sq_nonneg (b-(Real.log n)^2), h, hlog]
    have h₂ : 1 ≤ 16*(Real.log (2*b))^2 := by nlinarith only [hg]
    calc
      _ ≤ l+b-1 := by linarith
      _ ≤ (l+b-1)*(16*(Real.log (2*b))^2) :=
        le_mul_of_one_le_right (by linarith) h₂
      _ = _ := by ring

theorem band_budget (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : A = Real.log N/32)
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hh : 1 ≤ h) (hu : h ≤ N) :
    128*(N:ℝ)*(∑ l ∈ s, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2) ≤
      256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 := by
  let B := (N:ℝ)/h
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hL.trans hLN
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 1 ≤ B := by
    rw [show B = (N:ℝ)/h from rfl, le_div_iff₀ hp, one_mul]
    exact_mod_cast hu
  have hd : 0 < (L:ℝ)+B-1 := by linarith
  have he : 2*A^2*N ≤ (h:ℝ)*((L:ℝ)+B-1)*(Real.log (2*B))^2 := by
    calc
      _ = (h:ℝ)*(B*(Real.log N)^2)/512 := by
        rw [hA]
        unfold B
        field_simp
        ring
      _ ≤ (h:ℝ)*(16*((L:ℝ)+B-1)*(Real.log (2*B))^2)/512 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (budget hn hl hb hroot hlog) hp.le) (by norm_num)
      _ ≤ _ := by
        linarith only [mul_nonneg (mul_nonneg hp.le hd.le) (sq_nonneg (Real.log (2*B)))]
  apply (mul_le_mul_of_nonneg_left (sum_bound hL hLN hK hs hh hu A)
    (by positivity : (0:ℝ) ≤ 128*N)).trans
  rw [mul_div_assoc (2:ℝ) N h]
  change 128*(N:ℝ)*(4*A^2*N*(1/((L:ℝ)+B-1))) ≤
      256*(h:ℝ)*N*(Real.log (2*B))^2
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)]

end FourierBand
end

end TriangleMoments
