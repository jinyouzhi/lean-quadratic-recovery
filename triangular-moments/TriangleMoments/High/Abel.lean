import TriangleMoments.High.CutSigns

/-! An alternating sum with increasing coefficient magnitudes and decreasing
nonnegative weights is controlled by the last polynomial and the first weight. -/
noncomputable section
namespace TriangleMoments.LagInterpolation.Step
open Polynomial Finset CutKernel

private lemma abel_scalar {l p : ℕ} {M : ℝ} (hl : l ≤ p) (a w : ℕ → ℝ)
    (ha : ∀ t ∈ Icc l p, 0 ≤ a t)
    (hd : ∀ t, l ≤ t → t < p → a t ≤ a (t+1))
    (hw : ∀ t ∈ Icc l p, 0 ≤ w t ∧ w t ≤ M)
    (hm : ∀ t, l ≤ t → t < p → w (t+1) ≤ w t) :
    |∑ t ∈ Icc l p, (-1:ℝ)^t * w t * a t| ≤ M * a p := by
  let S (n : ℕ) := (-1:ℝ)^n * ∑ t ∈ Icc n p, (-1:ℝ)^t * w t * a t
  have sign (n : ℕ) : (-1:ℝ)^n * ((-1:ℝ)^n * w n * a n) = w n * a n := by
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]
    simp
  have hp := ha p (mem_Icc.mpr ⟨hl, le_rfl⟩)
  have step (n : ℕ) (hn : n ≤ p) (hn' : l ≤ n) :
      a n ≤ a p ∧ w n * (a n - a p) ≤ S n ∧ S n ≤ w n * a p := by
    induction hn using Nat.decreasingInduction with
    | self =>
      have he : S p = w p * a p := by
        unfold S
        rw [Icc_self, sum_singleton, sign]
      rw [he, sub_self, mul_zero]
      exact ⟨le_rfl, mul_nonneg (hw p (mem_Icc.mpr ⟨hl, le_rfl⟩)).1 hp, le_rfl⟩
    | of_succ n hn ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
      have had := hd n hn' hn
      have hwd := hm n hn' hn
      have hw' := (hw (n+1) (mem_Icc.mpr ⟨by omega, hn⟩)).1
      have he : S n = w n * a n - S (n+1) := by
        have hi : Icc n p = insert n (Icc (n+1) p) := by
          ext t
          simp only [mem_Icc, mem_insert]
          omega
        unfold S
        rw [hi, sum_insert (by simp), mul_add, sign, pow_succ]
        ring
      rw [he]
      refine ⟨had.trans h₁, ?_, ?_⟩
      · linarith only [h₃, mul_le_mul_of_nonneg_right hwd hp]
      · linarith only [h₂, mul_le_mul_of_nonneg_left had hw',
          mul_le_mul_of_nonneg_left (had.trans h₁) (sub_nonneg.mpr hwd)]
  obtain ⟨_, hs, hu⟩ := step l hl le_rfl
  have hw' := hw l (mem_Icc.mpr ⟨le_rfl, hl⟩)
  have hh : |S l| ≤ w l * a p := by
    refine abs_le.mpr ⟨?_, hu⟩
    linarith only [hs, mul_nonneg hw'.1 (ha l (mem_Icc.mpr ⟨le_rfl, hl⟩))]
  unfold S at hh
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hw'.2 hp)

/-- The mass bound has no factor depending on the number of summands. -/
theorem abel_mass {l p : ℕ} {M : ℝ} (hl : l ≤ p) (hM : 0 ≤ M)
    (f : ℕ → ℝ[X]) (w : ℕ → ℝ)
    (hf : ∀ t ∈ Icc l p, Alt (f t))
    (hd : ∀ t, l ≤ t → t < p → Alt (f (t+1) - f t))
    (hw : ∀ t ∈ Icc l p, 0 ≤ w t ∧ w t ≤ M)
    (hm : ∀ t, l ≤ t → t < p → w (t+1) ≤ w t) :
    mass (∑ t ∈ Icc l p, C ((-1:ℝ)^t * w t) * f t) ≤ M * mass (f p) := by
  let P := ∑ t ∈ Icc l p, C ((-1:ℝ)^t * w t) * f t
  have hc (i : ℕ) : |P.coeff i| ≤ M * |(f p).coeff i| := by
    let a (t : ℕ) := (-1:ℝ)^i * (f t).coeff i
    have ha (t : ℕ) (ht : t ∈ Icc l p) : 0 ≤ a t := hf t ht i
    have had (t : ℕ) (ht : l ≤ t) (ht' : t < p) : a t ≤ a (t+1) := by
      have h := hd t ht ht' i
      rw [coeff_sub, mul_sub] at h
      exact sub_nonneg.mp h
    have he : (∑ t ∈ Icc l p, (-1:ℝ)^t * w t * a t) = (-1:ℝ)^i * P.coeff i := by
      unfold P
      rw [finsetSum_coeff, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [coeff_C_mul]
      unfold a
      ring
    have h := abel_scalar hl a w ha had hw hm
    rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hM
    exact (le_abs_self (a p)).trans_eq (by simp [a, abs_mul, abs_pow])
  change mass P ≤ _
  apply (sum_le_sum (s:=P.support) fun i _ => hc i).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_le _ _) hM

end TriangleMoments.LagInterpolation.Step
end
