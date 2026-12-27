import TriangleMoments.High.LinearGrid
import TriangleMoments.High.CutCost

/-! A finite linear estimator for the triangular statistic. Its error
bound holds for all real inputs before imposing the signal model. -/
noncomputable section
namespace TriangleMoments
namespace LagInterpolation
open Polynomial Finset Moments FixedGrid CutKernel

/-- Only the positive lags carry both orientations of a pair. -/
def cutFilters (N : ℕ) : Filters := fun k =>
  grid N k (fun i => if 2*i+k ≤ N then (if k = 0 then 1 else 2 : ℝ) else 0)

theorem cut_orders (N : ℕ) : finiteOrders N (cutFilters N) := by
  intro k hk
  exact lt_of_le_of_lt (grid_order _ _ _) (by unfold order; omega)

private lemma cut_filter_mass (N k : ℕ) :
    mass (cutFilters N k) ≤
      2*mass (grid N k (fun i => if 2*i+k ≤ N then 1 else 0)) := by
  let r : ℝ := if k = 0 then 1 else 2
  have he : cutFilters N k = C r * grid N k (fun i => if 2*i+k ≤ N then 1 else 0) := by
    rw [cutFilters,grid,grid,mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases h : 2*(t+1)+k ≤ N <;> simp [h,r]
  rw [he]
  apply (mass_C_mul _ _).trans
  exact mul_le_mul_of_nonneg_right (by unfold r; split <;> norm_num) (mass_nonneg _)

/-- On the exact data the folded filter gives precisely the triangle. -/
theorem cut_exact (N : ℕ) (a : Signal) :
    (∑ k ∈ range N, readLag N k (cutFilters N k) (data N a)) = triangular N a := by
  let f : ℕ → ℕ → ℝ := fun i j => if i+j ≤ N then 1 else 0
  have hf (k : ℕ) : cutFilters N k = grid N k (folded f k) := by
    rw [cutFilters]
    congr 1
    funext i
    have h₁ : i+(i+k) = 2*i+k := by omega
    have h₂ : i+k+i = 2*i+k := by omega
    simp only [folded,f,h₁,h₂]
    split_ifs <;> norm_num
  simp_rw [hf]
  exact (decode_exact N f a).trans (Interpolation.triangle N a)

private lemma rounding_term {q : ℝ} (hq : 0 < q) (N : ℕ) (w x : ℝ) :
    |(N:ℝ)*q*(w*(rnd (x/q):ℝ)) - w*((N:ℝ)*x)| ≤ (N:ℝ)*q/2*|w| := by
  have he : |(rnd (x/q):ℝ)-x/q| ≤ 1/2 := by
    rw [rnd,abs_le]
    constructor <;> linarith only [Int.floor_le (x/q+1/2),Int.lt_floor_add_one (x/q+1/2)]
  have hh : (N:ℝ)*q*(w*(rnd (x/q):ℝ)) - w*((N:ℝ)*x) =
      (N:ℝ)*q*((rnd (x/q):ℝ)-x/q)*w := by
    rw [mul_sub, mul_assoc (N:ℝ) q (x/q), mul_div_cancel₀ _ hq.ne']
    ring
  rw [hh,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)*q)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

/-- Rounding error in any finite linear rule, relative to its response
on the exact moments. Only the polynomial supports enter this estimate. -/
theorem linear_record_error {N : ℕ} {q : ℝ} (hq : 0 < q) (P : Filters) (a : Signal) :
    |linearRule N q P (record N q a) -
      ∑ k ∈ range N, readLag N k (P k) (data N a)| ≤
        (N:ℝ)*q/2 * ∑ k ∈ range N, mass (P k) := by
  rw [linearRule, readCode, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [applyRow, readLag, mass, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  exact rounding_term hq N ((P k).coeff s) (data N a s k)

/-- The double weight at a positive lag cancels the half-step rounding error. -/
theorem cut_rule {N : ℕ} {q : ℝ} (hq : 0 < q) (a : Signal) :
    |linearRule N q (cutFilters N) (record N q a) - triangular N a| ≤ q*8^N := by
  rw [← cut_exact]
  apply (linear_record_error hq _ _).trans
  have hm := sum_le_sum (s:=range N) (fun k _ => cut_filter_mass N k)
  rw [← mul_sum] at hm
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (N:ℝ)*q/2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cut_total_cost_one N) hq.le)
  exact le_of_eq (by ring)

end LagInterpolation
namespace Risk
open LagInterpolation

/-- The minimax upper bound obtained by the explicit finite linear rule. -/
theorem cut_upper {N : ℕ} (hN : 3 ≤ N) (b : ℕ) :
    risk N b ≤ (1/2:ℝ)^b * 8^N := by
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) (by positivity)).mp
  exact via_estimator (E:=linearRule N ((1/2)^b) (cutFilters N))
    (fun a _ => cut_rule (by positivity) a)

end Risk
end TriangleMoments
end
