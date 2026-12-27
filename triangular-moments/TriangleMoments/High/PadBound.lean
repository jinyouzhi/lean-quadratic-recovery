import TriangleMoments.High.PadBasis
import TriangleMoments.High.PadGrid
import TriangleMoments.High.PadSum

/-! A small extension of the finite observation triangle suffices to
save an exponential factor in the norm of the interpolation rule. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset FixedGrid Moments CutKernel

variable {N k r t : ℕ} {q : ℝ}

def padFilters (N r : ℕ) : Filters := fun k =>
  padGrid N k r (fun i => if 2*i+k ≤ N then (if k = 0 then 1 else 2 : ℝ) else 0)

theorem padCost (hN : 8 ≤ N) (hr : 8*r ≤ N) (hk : k < N) :
    mass (padFilters N r k) ≤
      2 * (((2*N).choose (order N k):ℝ) * 2^(order N k) *
        (if k < r then 2*(4/5:ℝ)^r else 1)) := by
  let m := order N k
  let B : ℝ := (2*N).choose m
  have hB : 0 ≤ B := by unfold B; positivity
  have hsum : (∑ t ∈ range (m+1), (m.choose t:ℝ)) = 2^m := by
    rw [← Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    rfl
  rw [padFilters,padGrid]
  apply (mass_sum _ _).trans
  by_cases hh : k < r
  · rw [ite_eq_left hh]
    have ht := pad_tail_strong (show 6*r ≤ m by unfold m order; omega)
    calc
      _ ≤ ∑ t ∈ range (m+1), 2*B *
          ((if 3*t < m then (m.choose t:ℝ) else 0) + (4/5:ℝ)^r*m.choose t) := by
        apply sum_le_sum
        intro t ht'
        apply (mass_C_mul _ _).trans
        by_cases hcut : 2*(t+1)+k ≤ N
        · rw [ite_eq_left hcut]
          have hc : |(if k = 0 then 1 else 2 : ℝ)| ≤ 2 := by split <;> norm_num
          by_cases low : 3*t < m
          · rw [ite_eq_left low,ite_eq_right (by unfold m at low; omega :
                ¬(k < r ∧ order N k ≤ 3*t))]
            apply (mul_le_mul hc (basis_mass hk
              (show t ≤ m by have := mem_range.mp ht'; omega)) (mass_nonneg _) (by norm_num)).trans
            dsimp only [m,B]
            rw [← mul_assoc]
            gcongr
            exact le_add_of_nonneg_right (by positivity)
          · rw [ite_eq_right low,zero_add,ite_eq_left (And.intro hh (le_of_not_gt low))]
            apply (mul_le_mul hc (padded_mass_strong hN hr hh.le (le_of_not_gt low)
              (by omega)) (mass_nonneg _) (by norm_num)).trans
            dsimp only [m,B]
            exact le_of_eq (by ring)
        rw [ite_eq_right hcut,abs_zero,zero_mul]
        have hx : (0:ℝ) ≤ if 3*t < m then (m.choose t:ℝ) else 0 := by split <;> positivity
        positivity
      _ ≤ 2*B * ((4/5:ℝ)^r * 2^m + (4/5:ℝ)^r * 2^m) := by
        rw [← mul_sum,sum_add_distrib,← sum_filter,← mul_sum,hsum]
        gcongr
      _ = _ := by dsimp only [m,B]; ring
  · rw [ite_eq_right hh,mul_one]
    calc
      _ ≤ ∑ t ∈ range (m+1), 2*B*(m.choose t:ℝ) := by
        apply sum_le_sum
        intro t ht
        apply (mass_C_mul _ _).trans
        rw [ite_eq_right (by tauto : ¬(k < r ∧ order N k ≤ 3*t)),mul_assoc (2:ℝ)]
        apply mul_le_mul _ (basis_mass hk
          (show t ≤ m by have := mem_range.mp ht; omega)) (mass_nonneg _) (by norm_num)
        split_ifs <;> norm_num
      _ = _ := by rw [← mul_sum,hsum,mul_assoc]

theorem pad_rule (hN : 8 ≤ N) (hr : 8*r ≤ N) (hq : 0 < q) (a : Signal) :
    |linearRule N q (padFilters N r) (record N q a) - triangular N a| ≤
      3*N*q*8^N*(4/5:ℝ)^r := by
  have he := linear_record_error (N:=N) hq (padFilters N r) a
  have hx : (∑ k ∈ range N, readLag N k (padFilters N r k) (data N a)) = triangular N a :=
    padGrid_exact N r a
  rw [hx] at he
  have hc := sum_le_sum (s:=range N) (fun k hk => padCost hN hr (mem_range.mp hk))
  rw [← mul_sum] at hc
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul_of_nonneg_left (pad_sum_strong hr) (by norm_num))) (by positivity)).trans
  exact le_of_eq (by rw [show (8:ℝ) = 4*2 by norm_num,mul_pow (4:ℝ) 2]; ring)

end TriangleMoments.LagInterpolation
end
