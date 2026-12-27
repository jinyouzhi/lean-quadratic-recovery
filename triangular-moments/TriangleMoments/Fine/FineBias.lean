import TriangleMoments.Fine.Bounded
import TriangleMoments.Estimator.Bias

/-! The logarithm is linearized at the first moment bound for the displacement.
The affine term integrates to zero at that bound, so no additive error survives. -/
noncomputable section
namespace TriangleMoments.Approximation
open Windows CutKernel Moments Finset
open scoped Classical
variable {N n : ℕ} {B C : ℝ}

private lemma fine_point {a : Signal} (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    (he : EnergyControl N a C) (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    {U : ℝ} (hU : 0 < U) (hd : ∀ u, 0 ≤ density n u)
    {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    |density n u * S a N (sample N u) - density n u * S a N N| ≤
      (10*C*(Real.log U-1+(1+1/B)/U))*density n u +
      (10*C*((N/B)/U))*(|u| * density n u) := by
  obtain ⟨hi,hj⟩ := sample_bounds N hu
  have hm := bounded_modulus ha he hB hC _ hi
  have hl : Real.log (1+(Nat.dist (sample N u) N:ℝ)/B) ≤
      Real.log U-1+(1+(1+N*|u|)/B)/U := by
    have ht := tangent (1+(Nat.dist (sample N u) N:ℝ)/B) U (by positivity) hU
    have hs := div_le_div_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right hj hB.le) 1) hU.le
    linarith only [ht,hs]
  rw [← mul_sub, abs_mul, abs_of_nonneg (hd _)]
  apply (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hl (by have := he.nonneg; positivity))) (hd _)).trans
  exact le_of_eq (by ring)

/-- Bias for a signal whose windows and individual entries are controlled. -/
theorem fine_bias {a : Signal} (hN : 3 ≤ N) (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    (he : EnergyControl N a C) (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    (hn : 1 ≤ n) (ho : Odd n) :
    |weighted a N (cut n) - triangular N a| ≤
      10*C*Real.log (1+(1+32*(N:ℝ)/n)/B) := by
  obtain ⟨hc,hd,hi,hj⟩ := normalized hn ho
  obtain ⟨hv,havg⟩ := average a hN n
  let U := 1+(1+32*(N:ℝ)/n)/B
  let J := 10*C*(Real.log U-1+(1+1/B)/U)
  let P := 10*C*((N/B)/U)
  have hU : 0 < U := by unfold U; positivity
  have hc' := he.nonneg
  have pt : 0 ≤ P := by unfold P; positivity
  have h1 := (hc.mul (continuous_const (y:=S a N N))).intervalIntegrable
    (μ:=MeasureTheory.volume) (-1:ℝ) 1
  have h2 := (continuous_const (y:=J) |>.mul hc).intervalIntegrable
    (μ:=MeasureTheory.volume) (-1:ℝ) 1
  have h3 := (continuous_const (y:=P) |>.mul (continuous_id'.abs.mul hc)).intervalIntegrable
    (μ:=MeasureTheory.volume) (-1:ℝ) 1
  change IntervalIntegrable (fun u => density n u * S a N N) MeasureTheory.volume (-1) 1 at h1
  change IntervalIntegrable (fun u => J*density n u) MeasureTheory.volume (-1) 1 at h2
  change IntervalIntegrable (fun u => P*(|u| * density n u)) MeasureTheory.volume (-1) 1 at h3
  have h4 : (∫ u in (-1:ℝ)..1, density n u * S a N (sample N u) - density n u * S a N N) =
      weighted a N (cut n) - triangular N a := by
    rw [intervalIntegral.integral_sub hv h1, havg, intervalIntegral.integral_mul_const, hi, one_mul]
    rw [total_eq]
    rfl
  have h5 := (hv.sub h1).abs
  rw [← h4]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ) ≤ 1)).trans
  apply (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    h5 (h2.add h3) (fun _ hu => fine_point ha he hB hC hU hd hu)).trans
  rw [intervalIntegral.integral_add h2 h3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hi, mul_one]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hj pt) J).trans
  change J + P*(32/(n:ℝ)) ≤ 10*C*Real.log U
  calc
    _ = 10*C*(Real.log U - 1 + U/U) := by
      unfold J P
      rw [show U/U = (1+(1+32*(N:ℝ)/n)/B)/U from rfl]
      ring
    _ ≤ 10*C*Real.log U := by rw [div_self hU.ne', sub_add_cancel]

end TriangleMoments.Approximation
end
