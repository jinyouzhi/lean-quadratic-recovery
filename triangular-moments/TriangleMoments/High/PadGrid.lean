import TriangleMoments.High.PadDef
import TriangleMoments.High.CutRule

/-! Extra moments are read only at small lags. The additional factors
leave all cardinal values unchanged at the sample points. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments

/-- Pad selected cardinal polynomials on the first `r` lags. -/
def padGrid (N k r : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ t ∈ range (order N k + 1), C (f (t+1)) *
    (if k < r ∧ order N k ≤ 3*t then padded N k t r else basis N k t)

theorem padGrid_order (N k r : ℕ) (f : ℕ → ℝ) :
    (padGrid N k r f).natDegree ≤ order N k + (if k < r then r else 0) := by
  rw [padGrid]
  apply natDegree_sum_le_of_forall_le
  intro t ht
  have hb := basis_order (N:=N) (k:=k) (Nat.lt_succ_iff.mp (mem_range.mp ht))
  apply (natDegree_C_mul_le _ _).trans
  split
  · next h =>
      rw [padded, ite_eq_left h.1]
      apply natDegree_mul_le.trans
      apply Nat.add_le_add hb
      rw [natDegree_pow]
      have he : ((1:ℝ[X]) + X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans he)).trans_eq (Nat.mul_one _)
  · exact hb.trans (Nat.le_add_right _ _)

theorem padGrid_eval {N k i : ℕ} (hk : k < N) (hi : i ∈ Moments.diag N k)
    (r : ℕ) (f : ℕ → ℝ) : (padGrid N k r f).eval (Moments.midpoint N k i) = f i := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  have hu : i-1 ≤ order N k := by unfold order; omega
  have he (t : ℕ) :
      (if k < r ∧ order N k ≤ 3*t then padded N k t r else basis N k t).eval
        (Moments.midpoint N k i) = if i-1 = t then 1 else 0 := by
    have hb : (basis N k t).eval (Moments.midpoint N k i) = if i-1 = t then 1 else 0 := by
      simpa only [Nat.sub_add_cancel hi₁] using basis_eval hk hu t
    split
    · rw [padded, eval_mul, hb]
      by_cases ht : i-1 = t
      · have hp : 0 < 1 + Moments.midpoint N k i := by unfold Moments.midpoint; positivity
        rw [eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, ← ht, Nat.sub_add_cancel hi₁,
          inv_mul_cancel₀ hp.ne', one_pow, mul_one]
      · rw [ite_eq_right ht, zero_mul]
    · exact hb
  rw [padGrid, eval_finsetSum]
  simp only [eval_mul, eval_C, he]
  simp only [mul_ite, mul_one, mul_zero]
  simp [sum_ite_eq, Nat.lt_succ_of_le hu, Nat.sub_add_cancel hi₁]

/-- Each polynomial matters only through its values on that lag's nodes. -/
theorem read_at_nodes {N k : ℕ} (hk : k < N) (p : ℝ[X]) (a : Signal) :
    readLag N k p (data N a) =
      ∑ i ∈ Moments.diag N k, p.eval (Moments.midpoint N k i) * (a i * a (i+k)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [readLag]
  simp_rw [data, mul_div_cancel₀ _ hn.ne', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum, Polynomial.sum_def, sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- On unrounded data the extra factors preserve the triangular statistic. -/
theorem padGrid_exact (N r : ℕ) (a : Signal) :
    (∑ k ∈ range N, readLag N k (padGrid N k r
      (fun i => if 2*i+k ≤ N then (if k = 0 then 1 else 2 : ℝ) else 0)) (data N a)) =
      triangular N a := by
  rw [← cut_exact N a]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [read_at_nodes hk', read_at_nodes hk', cutFilters]
  refine sum_congr rfl fun i hi => ?_
  rw [padGrid_eval hk' hi, grid_eval hk' hi]

end TriangleMoments.LagInterpolation
end
