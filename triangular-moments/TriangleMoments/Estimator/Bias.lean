import TriangleMoments.Estimator.Average
import TriangleMoments.Estimator.Estimate
import TriangleMoments.Estimator.Bits

namespace TriangleMoments

/-! Bound the displacement error by a tangent line to the logarithm.
No differentiability of the discrete triangular sum is assumed. -/
noncomputable section
namespace Approximation
open Windows CutKernel Windows Moments
open scoped Classical
variable {N n : ℕ}

def budget (N : ℕ) := 2048*(N:ℝ)*(Real.log (2*N))^2
def scale (N n : ℕ) := 2 + 32*(N:ℝ)/n

lemma budget_nonneg (N : ℕ) : 0 ≤ budget N := by unfold budget; positivity
lemma scale_pos (N n : ℕ) : 0 < scale N n := by unfold scale; positivity

theorem tangent (x B : ℝ) (hx : 0 < x) (hb : 0 < B) :
    1+Real.log x ≤ Real.log B+x/B := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hb)
  rw [Real.log_div hx.ne' hb.ne'] at h
  linarith

theorem point {a : Signal} (ha : Windows.LogEnergy N a)
    (hd : ∀ u, 0 ≤ density n u) {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    |density n u * S a N (sample N u) - density n u * S a N N| ≤
      (budget N*(Real.log (scale N n)+2/scale N n)) * density n u +
      (budget N*(N/scale N n)) * (|u| * density n u) := by
  obtain ⟨hi,hj⟩ := sample_bounds N hu
  have he := log_modulus ha _ hi
  have hh : 1 + Real.log (1+(Nat.dist (sample N u) N:ℝ)) ≤
      Real.log (scale N n)+(2+N*|u|)/scale N n := by
    apply (tangent _ _ (by positivity) (scale_pos N n)).trans
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (by linarith only [hj]) (scale_pos _ _).le
  rw [← mul_sub,abs_mul,abs_of_nonneg (hd _)]
  apply (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh (budget_nonneg N))) (hd _)).trans
  change density n u * (budget N * _) ≤ _
  exact le_of_eq (by ring)

theorem bias {a : Signal} (hN : 3 ≤ N) (ha : Windows.LogEnergy N a)
    (hn : 1 ≤ n) (ho : Odd n) :
    |weighted a N (cut n) - triangular N a| ≤
      budget N * (2 + Real.log (2 + 32*(N:ℝ)/n)) := by
  obtain ⟨hc,hd,hi,hj⟩ := normalized hn ho
  obtain ⟨hv,he⟩ := average a hN n
  let B := scale N n
  let V := budget N
  let J := V*(Real.log B+2/B)
  let P := V*(N/B)
  have vv : 0 ≤ V := budget_nonneg _
  have bb : 0 < B := scale_pos _ _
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
    rw [intervalIntegral.integral_sub hv h1,he,intervalIntegral.integral_mul_const,hi,one_mul]
    change _ - S a N N = _ - Moments.triangular N a
    rw [total_eq]
    rfl
  have h5 := (hv.sub h1).abs
  rw [← h4]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ) ≤ 1)).trans
  apply (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    h5 (h2.add h3) (fun _ hu => point ha hd hu)).trans
  rw [intervalIntegral.integral_add h2 h3,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hi,mul_one]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hj pt) J).trans
  change J + P*(32/(n:ℝ)) ≤ V * (2 + Real.log B)
  calc
    _ = V * (Real.log B+B/B) := by
      unfold J P
      rw [show B/B = (2+32*(N:ℝ)/n)/B from rfl]
      ring
    _ ≤ _ := by
      rw [div_self bb.ne']
      exact mul_le_mul_of_nonneg_left (by linarith) vv
end Approximation
end

end TriangleMoments
