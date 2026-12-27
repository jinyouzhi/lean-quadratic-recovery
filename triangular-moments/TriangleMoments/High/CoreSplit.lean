import TriangleMoments.High.PadBound
import TriangleMoments.High.CoreTail

/-! Split the triangular prefix into its short initial part and the
part on which every padded cardinal has the same final factors. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel

variable {N k l p r t : ℕ}

def paddedCut (N k r : ℕ) :=
  padGrid N k r (fun i => if 2*i+k ≤ N then 1 else 0)

theorem pad_filters_cost (N k r : ℕ) :
    mass (padFilters N r k) ≤ 2*mass (paddedCut N k r) := by
  let b : ℝ := if k=0 then 1 else 2
  have he : padFilters N r k = C b * paddedCut N k r := by
    rw [padFilters,paddedCut,padGrid,padGrid,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hh : 2*(i+1)+k ≤ N <;> simp [hh,b]
  rw [he]
  apply (mass_C_mul _ _).trans
  exact mul_le_mul_of_nonneg_right (by unfold b; split <;> norm_num) (mass_nonneg _)

theorem pad_inactive (hk : r ≤ k) :
    paddedCut N k r = grid N k (fun i => if 2*i+k ≤ N then 1 else 0) := by
  simp [paddedCut,padGrid,grid,not_lt.mpr hk]

theorem pad_split (hk : k < r) (hl : l = (order N k+2)/3)
    (hp : p+1 = (N-k)/2) (hu : l ≤ p) :
    paddedCut N k r = (∑ t ∈ range l, basis N k t) +
      ∑ t ∈ Icc l p, padded N k t r := by
  have he : (range (order N k+1)).filter (fun t => 2*(t+1)+k ≤ N) =
      range l ∪ Icc l p := by
    ext i
    simp only [mem_filter,mem_range,mem_union,mem_Icc,order]
    omega
  have hd : Disjoint (range l) (Icc l p) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_range.mp hi).not_ge (mem_Icc.mp hj).1
  let f (t : ℕ) := if k<r ∧ order N k ≤ 3*t then padded N k t r else basis N k t
  have hx : paddedCut N k r =
      ∑ t ∈ (range (order N k+1)).filter (fun t => 2*(t+1)+k ≤ N), f t := by
    rw [paddedCut,padGrid,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : 2*(i+1)+k ≤ N <;> simp [h,f]
  rw [hx,he,sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
  · apply sum_congr rfl
    intro i hi
    have := mem_Icc.mp hi
    exact ite_eq_left (by omega)

namespace Step

def padWeight (N k r t : ℕ) := ((1+Moments.midpoint N k (t+1))⁻¹)^r

theorem padded_core (h : t+r ≤ order N k) :
    padded N k t r =
      C ((-1:ℝ)^t * padWeight N k r t) * core N k r t * (sharedEnd N k r * (1+X)^r) := by
  rw [padded,basis_eq,core_factor h,padWeight,mul_pow,map_mul,map_pow,map_pow]
  ring

theorem pad_weight_bound (hN : 0 < N) (ht : order N k ≤ 3*t) :
    0 ≤ padWeight N k r t ∧ padWeight N k r t ≤ (3/4:ℝ)^r := by
  have hx : 1/3 ≤ Moments.midpoint N k (t+1) := by
    unfold Moments.midpoint
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (show 1*(2*N) ≤ (2*(t+1)+k)*3 by unfold order at ht; omega)
  have hh : 0 < 1 + Moments.midpoint N k (t+1) := by linarith
  unfold padWeight
  refine ⟨by positivity, pow_le_pow_left₀ (by positivity) ?_ _⟩
  rw [← one_div,div_le_div_iff₀ hh (by norm_num)]
  linarith

theorem pad_weight_mono (N k r t : ℕ) : padWeight N k r (t+1) ≤ padWeight N k r t := by
  unfold padWeight Moments.midpoint
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  omega

end Step
end TriangleMoments.LagInterpolation
end
