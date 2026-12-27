import TriangleMoments.Rate.Minimax

/-! Scaling transfers a fine-grid decision rule to any coarser dyadic grid.
This does not require that the rounding cells be nested. -/
noncomputable section
namespace TriangleMoments.Risk
open Moments FixedGrid
variable {N b d : ℕ}

/-- The minimax risk measured in units of the grid spacing is nondecreasing. -/
theorem grid_units_mono (hN : 3 ≤ N) (b d : ℕ) :
    (2:ℝ)^b * risk N b ≤ (2:ℝ)^(b+d) * risk N (b+d) := by
  rw [pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let r := Real.sqrt ((1/2:ℝ)^d)
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr2 : r^2 = (1/2:ℝ)^d := Real.sq_sqrt (by positivity)
  have hrec (a : Signal) :
      record N ((1/2)^b) a = record N ((1/2)^(b+d)) (scale r a) := by
    funext s k
    rw [record, record, scale_data, hr2, pow_add]
    congr 1
    field_simp
  by_contra! h
  let c := (risk N b / 2^d + risk N (b+d))/2
  have hh : risk N (b+d) < risk N b / 2^d := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact h
  have hc : risk N (b+d) < c := by unfold c; linarith
  have hpos : 0 ≤ c := ENNReal.toReal_nonneg.trans hc.le
  obtain ⟨E,hE⟩ := near_best hN hpos hc
  have he (a : Signal) (ha : Model.Admissible N a) :
      |2^d * E (record N ((1/2)^b) a) - triangular N a| ≤ 2^d * c := by
    have hw := hE _ (scale_ok ha hr)
    rw [← hrec, scale_tri, hr2] at hw
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 2^d by positivity))
    conv_rhs => rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^d by positivity), ← abs_mul]
    rw [mul_sub, ← mul_assoc, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]
  have hu : risk N b ≤ (2:ℝ)^d * c :=
    (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) (by positivity)).mp
      (via_estimator (E:=fun z => 2^d * E z) he)
  have hc' : c < risk N b / 2^d := by unfold c; linarith
  exact (not_le.mpr ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp hc'))) hu

end TriangleMoments.Risk
end
