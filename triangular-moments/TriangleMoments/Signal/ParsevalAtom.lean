import TriangleMoments.Signal.ParsevalBase

namespace TriangleMoments

/-! The frequency-space estimate of the first-difference atoms. -/
noncomputable section
namespace FourierBand
open Finset Cancellation

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A : ℝ} {τ : ℂ}

private lemma scale_sq (N : ℕ) (A : ℝ) :
    (amp N A N)^2 = A^2 / N := by
  by_cases hn : N = 0
  · simp [amp, hn]
  rw [amp, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

private lemma scale_mul (N : ℕ) (A : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    amp N A l * ((l:ℝ)/N) = amp N A N := by
  have hp : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  unfold amp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]

private lemma single_coeff {l : ℕ} (hL : 1 ≤ L) (hl : L ≤ l)
    (hA : 0 ≤ A) (hτ : ‖τ‖ = 1) (N : ℕ) :
    ‖PV.left N A τ 1 l‖ ≤ 7 * amp N A N ∧
    ‖PV.right N A τ 1 l‖ ≤ amp N A L := by
  rw [PV.left_norm hA hτ, PV.right_norm hA hτ]
  have hp : 0 ≤ amp N A l := by unfold amp; positivity
  have hb : ‖1 - PV.rot N l 1‖ ≤ 7*((l:ℝ)/N) := by
    have h := PV.rot_gap N l 1
    rw [Nat.cast_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨(mul_le_mul_of_nonneg_left hb hp).trans_eq ?_,?_⟩
  · rw [mul_left_comm, scale_mul N A (hL.trans hl)]
  · exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast
      (show 0 < L by omega)) (by exact_mod_cast hl)

private lemma step_one (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N) (i : ℕ) :
    ‖(PV.step g 1 i : ℂ)‖ ≤ (L:ℝ)/N := by
  rw [Complex.norm_real, Real.norm_eq_abs, PV.step, Nat.cast_one]
  apply (hlip i).trans
  by_cases hn : N = 0
  · simp [hn]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private lemma atom_split (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (l i : ℕ) :
    atom N A τ g l i =
      PV.left N A τ 1 l * ((g i:ℂ) * tone N i l) +
      PV.right N A τ 1 l * ((PV.step g 1 i:ℂ) * tone N i l) := by
  rw [PV.tone_swap N i l]
  simpa only [Nat.cast_one, atom] using PV.carrier_delta N A τ g l 1 i

private lemma band_subset (hL : 1 ≤ L) (hK : 4*K ≤ N) (hs : s ⊆ Icc L K) :
    s ⊆ Icc 1 N := by
  intro l hl
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hl)
  exact mem_Icc.mpr ⟨hL.trans h1,by omega⟩

theorem atom_parseval (hN : 3 ≤ N) (hL : 1 ≤ L) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : ∀ i, |g i| ≤ 1) (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N)
    {I : Finset ℕ} (hI : I ⊆ Icc 1 N) :
    (∑ l ∈ s, ‖∑ i ∈ I, atom N A τ g l i‖^2) ≤ 128*A^2*I.card := by
  let c := fun i : ℕ => (g i : ℂ)
  let d := fun i : ℕ => (PV.step g 1 i : ℂ)
  let u := amp N A N
  let v := amp N A L
  have hu : 0 ≤ u := by unfold u amp; positivity
  have hv : 0 ≤ v := by unfold v amp; positivity
  have hm : v * ((L:ℝ)/N) = u := scale_mul N A hL
  have hcoeff : ∀ l ∈ s,
      ‖PV.left N A τ 1 l‖ ≤ 7*u ∧ ‖PV.right N A τ 1 l‖ ≤ v :=
    fun l h => single_coeff hL (mem_Icc.mp (hs h)).1 hA hτ N
  have he (l : ℕ) : (∑ i ∈ I, atom N A τ g l i) =
      PV.left N A τ 1 l * PV.series N I c l +
      PV.right N A τ 1 l * PV.series N I d l := by
    simp only [PV.series, c, d, mul_sum, ← sum_add_distrib, atom_split]
  simp_rw [he]
  apply (PV.pair hN (dvd_refl N) hI (band_subset hL hK hs) c d
    (PV.left N A τ 1) (PV.right N A τ 1)
    (fun l hl => (hcoeff l hl).1) (fun l hl => (hcoeff l hl).2)).trans
  calc
    _ ≤ (N:ℝ) * ∑ _i ∈ I, 128*u^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      have hc : ‖c i‖ ≤ 1 := by
        rw [show c i = (g i:ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hg i
      have hd : ‖d i‖ ≤ (L:ℝ)/N := step_one hlip i
      calc
        _ ≤ 3/2*(7*u)^2*1^2 + 3*v^2*((L:ℝ)/N)^2 := by gcongr
        _ ≤ _ := by
          rw [mul_assoc 3, ← mul_pow, hm]
          nlinarith [sq_nonneg u]
    _ = _ := by
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      rw [sum_const, nsmul_eq_mul, show u^2 = A^2/N from scale_sq N A]
      field_simp

/-- The pointwise energy cost depends on the number of active frequencies. -/
theorem atom_single (hL : 1 ≤ L)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : ∀ i, |g i| ≤ 1) (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N)
    (i : ℕ) : (∑ l ∈ s, ‖atom N A τ g l i‖^2) ≤ 64*A^2*s.card/N := by
  let u := amp N A N
  let v := amp N A L
  have hu : 0 ≤ u := by unfold u amp; positivity
  have hv : 0 ≤ v := by unfold v amp; positivity
  have hm : v * ((L:ℝ)/N) = u := scale_mul N A hL
  calc
    _ ≤ ∑ _l ∈ s, (8*u)^2 := by
      refine sum_le_sum fun l hl => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      obtain ⟨h₁,h₂⟩ := single_coeff hL (mem_Icc.mp (hs hl)).1 hA hτ N
      rw [atom_split]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖tone N i l‖ = 1 from phase_norm _,
        mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul h₁ (hg i) (abs_nonneg _) (by positivity))
        (mul_le_mul h₂ (step_one hlip i) (norm_nonneg _) hv)).trans_eq
        (by change 7*u*1 + v*((L:ℝ)/N) = _; rw [hm]; ring)
    _ = (s.card:ℝ)*(8*u)^2 := by rw [sum_const, nsmul_eq_mul]
    _ = _ := by rw [mul_pow, show u^2 = A^2/N from scale_sq N A]; ring

end FourierBand
end

end TriangleMoments
