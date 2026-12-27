import Mathlib

/-! Consecutive extrapolation ratios for Newton basis polynomials. -/
namespace TriangleMoments.LagInterpolation

/-- Ratio of the values at `-N+s+1` and `-N+s` on lag `k`. -/
noncomputable def shiftRatio (N k s : ℕ) : ℝ :=
  ((N:ℝ)-s)/(2*N-k-1-s)

variable {N k s : ℕ}

private lemma shift_region (hN : 32 ≤ N) (hk : k ≤ N/32+1) (hs : s ≤ N/32+1) :
    2*((k:ℝ)+s+1) ≤ N := by
  exact_mod_cast (show 2*(k+s+1) ≤ N by omega)

theorem shiftRatio_range (hN : 32 ≤ N) (hk : k ≤ N/32+1) (hs : s ≤ N/32+1) :
    0 ≤ shiftRatio N k s ∧ shiftRatio N k s ≤ 3/4 := by
  have ht := shift_region hN hk hs
  have hk' := Nat.cast_nonneg (α:=ℝ) k
  have hs' := Nat.cast_nonneg (α:=ℝ) s
  have hd : 0 < 2*(N:ℝ)-k-1-s := by linarith
  unfold shiftRatio
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [div_le_iff₀ hd]
    linarith

theorem shiftRatio_half (hN : 32 ≤ N) (hk : k ≤ N/32+1) (hs : s ≤ N/32+1) :
    |shiftRatio N k s - 1/2| * N ≤ (k:ℝ)+s+1 := by
  have ht := shift_region hN hk hs
  have hk' := Nat.cast_nonneg (α:=ℝ) k
  have hs' := Nat.cast_nonneg (α:=ℝ) s
  have hd : 0 < 2*(N:ℝ)-k-1-s := by linarith
  have he : shiftRatio N k s - 1/2 = ((k:ℝ)+1-s) / (2*(2*N-k-1-s)) := by
    unfold shiftRatio
    rw [eq_div_iff (by positivity), mul_comm (2:ℝ) (2*(N:ℝ)-k-1-s), ← mul_assoc, sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*(2*(N:ℝ)-k-1-s)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) (by linarith)
    (by positivity) (by positivity)

theorem shiftRatio_cross (hN : 32 ≤ N) (hk : k ≤ N/32) :
    (1 - shiftRatio N k 1) * shiftRatio N k 0 =
      shiftRatio N (k+1) 0 * (1 - shiftRatio N k 0) := by
  have ht : 2*((k:ℝ)+1) ≤ N := by exact_mod_cast (show 2*(k+1) ≤ N by omega)
  have hk' := Nat.cast_nonneg (α:=ℝ) k
  have ha : 0 < 2*(N:ℝ)-k-1 := by linarith
  have hb : 0 < 2*(N:ℝ)-k-1-1 := by linarith
  simp only [shiftRatio, Nat.cast_zero, Nat.cast_one, Nat.cast_add, sub_zero]
  have he (x y : ℝ) (hy : 0 < y) : 1-x/y = (y-x)/y := by
    rw [eq_div_iff hy.ne', sub_mul, div_mul_cancel₀ _ hy.ne', one_mul]
  rw [he _ _ hb, he _ _ ha]
  ring

theorem shiftRatio_gap (hN : 32 ≤ N) (hk : k ≤ N/32) :
    1 ≤ 4*(N:ℝ) * (shiftRatio N (k+1) 0 - shiftRatio N k 0) := by
  have ht : 2*((k:ℝ)+1) ≤ N := by exact_mod_cast (show 2*(k+1) ≤ N by omega)
  have hk' := Nat.cast_nonneg (α:=ℝ) k
  have ha : 0 < 2*(N:ℝ)-k-1 := by linarith
  have hb : 0 < 2*(N:ℝ)-(k+1)-1 := by linarith
  have hd : shiftRatio N (k+1) 0 - shiftRatio N k 0 =
      (N:ℝ) / ((2*N-k-1)*(2*N-(k+1)-1)) := by
    simp only [shiftRatio, Nat.cast_zero, Nat.cast_one, Nat.cast_add, sub_zero]
    rw [eq_div_iff (mul_pos ha hb).ne', sub_mul, ← mul_assoc _ _ (2*(N:ℝ)-(k+1)-1),
      mul_right_comm _ _ (2*(N:ℝ)-(k+1)-1), div_mul_cancel₀ _ hb.ne',
      ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    ring
  rw [hd, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  apply le_trans _ (le_of_eq (show (2*(N:ℝ))*(2*N) = 4*N*N by ring))
  exact mul_le_mul (by linarith) (by linarith) hb.le (by positivity)

end TriangleMoments.LagInterpolation
