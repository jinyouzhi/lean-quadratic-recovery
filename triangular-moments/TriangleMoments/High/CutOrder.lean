import TriangleMoments.High.CutSigns

/-! Before the middle of a lag, successive oriented cardinal polynomials
increase coefficientwise in the negative variable. Adjacent nodes share
all but one factor. -/
noncomputable section
namespace TriangleMoments.LagInterpolation.Step
open Polynomial Finset
variable {N k t r : ℕ}

private lemma reflected (N k t : ℕ) :
    (∏ j ∈ range t,
      (C (N:ℝ) * X - C (offset k + ((t:ℝ)-(j+1))))) =
      C ((-1:ℝ)^t) * ∏ j ∈ range t, factor N k j := by
  calc
    _ = ∏ j ∈ range t, C (-1:ℝ) * factor N k (t-1-j) := by
      refine prod_congr rfl fun j hj => ?_
      have hjt := mem_range.mp hj
      have he : (t:ℝ)-(j+1) = ((t-1-j:ℕ):ℝ) := by
        rw [sub_eq_iff_eq_add]
        exact_mod_cast (show t=t-1-j+(j+1) by omega)
      rw [he,factor,map_neg,map_one]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_range,prod_range_reflect,map_pow]

theorem basis_eq (N k t : ℕ) :
    basis N k t = C ((-1:ℝ)^t) * oriented N k t := by
  have he (j : ℕ) : (offset k + ((t:ℝ) + (j+1))) = offset k + ((t+(j+1):ℕ):ℝ) := by
    push_cast
    rfl
  rw [basis,prod_mul_distrib,prod_mul_distrib,reflected,oriented,left,right]
  simp only [denom,he,factor]
  ring

lemma left_next (N k t : ℕ) :
    left N k (t+1) = left N k t * (C ((t:ℝ)+1)⁻¹ * factor N k t) := by
  simp only [left,denom,prod_range_succ]
  ring

private lemma right_next (N k t r : ℕ) :
    right N k t (r+1) =
      right N k (t+1) r * (C ((r:ℝ)+1)⁻¹ * factor N k (t+1)) := by
  rw [right,denom,prod_range_succ,prod_range_succ',right,denom]
  simp only [show ∀ j : ℕ, t + (j+1+1) = t+1+(j+1) by intro; omega]
  ring

private lemma constant_mono (h : t < r) (k : ℕ) :
    ((r:ℝ)+1)⁻¹ * (offset k + ((t+1:ℕ):ℝ)) ≤
      ((t:ℝ)+1)⁻¹ * (offset k + t) := by
  have ht : (t:ℝ)+1 ≤ r := by exact_mod_cast h
  have hk : 1 ≤ offset k := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ offset k + t := by linarith
  rw [inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith only [hk,mul_le_mul_of_nonneg_right ht hp]

lemma factor_gap (h : t < r) (N k : ℕ) :
    Alt (C ((t:ℝ)+1)⁻¹ * factor N k t -
      C ((r:ℝ)+1)⁻¹ * factor N k (t+1)) := by
  have ht : (t:ℝ)+1 ≤ r := by exact_mod_cast h
  have hv : ((r:ℝ)+1)⁻¹ * N ≤ ((t:ℝ)+1)⁻¹ * N := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc := Alt.linear (sub_nonneg.mpr (constant_mono h k)) (sub_nonneg.mpr hv)
  convert hc using 1
  simp only [factor,map_sub,map_mul]
  ring

theorem alt_gap (h : 2*(t+2) ≤ N-k) :
    Alt (oriented N k (t+1) - oriented N k t) := by
  let r := order N k - (t+1)
  have ht : t < r := by unfold r order; omega
  have he : order N k - t = r+1 := by unfold r order; omega
  rw [oriented,oriented,he,left_next,right_next]
  have hp := ((alt_left N k t).mul (alt_right N k (t+1) r)).mul (factor_gap ht N k)
  convert hp using 1
  unfold r
  ring

end TriangleMoments.LagInterpolation.Step
end
