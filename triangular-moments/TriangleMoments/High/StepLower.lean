import TriangleMoments.High.StepBasis

/-!
Bounds for extrapolating a polynomial that takes the values of a single
step on consecutive integers. Its first difference is a signed cardinal
polynomial, so summing outside the grid entails no cancellation.
-/

noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

private lemma diff_degree {n : ℕ} (P : ℝ[X]) (hp : P.natDegree < n+2) :
    (P - taylor 1 P).natDegree ≤ n := by
  by_cases hz : P = 0
  · simp [hz]
  by_cases hq : P - taylor 1 P = 0
  · rw [hq, natDegree_zero]
    omega
  have h := Polynomial.degree_sub_lt_left (degree_taylor P 1).symm hz (leadingCoeff_taylor 1 P).symm
  rw [degree_eq_natDegree hq, degree_eq_natDegree hz] at h
  have h' : (P - taylor 1 P).natDegree < P.natDegree := by exact_mod_cast h
  omega

private lemma difference_pulse {n t : ℕ} (ht : t ≤ n) (P : ℝ[X]) (hp : P.natDegree < n+2)
    (he : ∀ i ∈ Icc 1 (n+2), P.eval (i:ℝ) = if i ≤ t+1 then 1 else 0) :
    P - taylor 1 P = cardinalStep n t := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun i : Fin (n+1) => (i.val:ℝ) + 1)
  · intro i j hij
    apply Fin.ext
    exact_mod_cast (add_right_cancel hij)
  · intro i
    have hlt : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have ha := he (i.val+1) (mem_Icc.mpr (by omega))
    have hb := he ((i.val+1)+1) (mem_Icc.mpr (by omega))
    simp only [Nat.cast_add, Nat.cast_one] at ha hb
    rw [eval_sub, taylor_eval, ha, hb, cardinalStep_eval hlt t]
    split_ifs <;> first | omega | norm_num
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (diff_degree P hp) (cardinalStep_degree ht))

private lemma telescope (P : ℝ[X]) (m : ℕ) :
    (∑ j ∈ range (m+1), (P - taylor 1 P).eval (-(j:ℝ))) = P.eval (-(m:ℝ)) - P.eval 1 := by
  induction m with
  | zero => simp [eval_sub, taylor_eval]
  | succ m ih =>
    rw [sum_range_succ, ih, eval_sub, taylor_eval, Nat.cast_succ,
        show -((m:ℝ)+1)+1=-(m:ℝ) by ring]
    ring

/-- A step with its last one at node t+1, observed at nodes 1 through n+2,
can be extrapolated to the left with a sharp sign and a binomial lower bound. -/
theorem step_extrapolation {n t : ℕ} (ht : t ≤ n) (m : ℕ) (P : ℝ[X])
    (hp : P.natDegree < n+2)
    (he : ∀ i ∈ Icc 1 (n+2), P.eval (i:ℝ) = if i ≤ t+1 then 1 else 0) :
    (n.choose t:ℝ) * (m+n+1).choose (n+1) ≤ (-1:ℝ)^t * (P.eval (-(m:ℝ)) - 1) := by
  have hc := difference_pulse ht P hp he
  have hP : P.eval 1 = 1 := by simpa using he 1 (mem_Icc.mpr (by omega))
  have hsum := Finset.sum_le_sum (s:=range (m+1)) (fun j _ => cardinalStep_negative ht j)
  rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_add_choose, ← mul_sum, ← hc,
      telescope, hP] at hsum
  exact hsum

/-- Signed lower bound at -1 for the half-grid step on the diagonal. -/
theorem step_lower_signed {N : ℕ} (hN : 3 ≤ N) (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Finset.Icc 1 N, p.eval ((i:ℝ)/N) = if 2*i ≤ N then 1 else 0) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      (-1:ℝ)^(N/2-1) * (p.eval (-1) - 1) := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let n := N-2
  let t := N/2-1
  have hv : n+2 = N := by unfold n; omega
  have ht : t ≤ n := by unfold t n; omega
  let P := p.comp (C ((N:ℝ)⁻¹)*X)
  have hh (z:ℝ) : P.eval z = p.eval (z/N) := by
    unfold P
    rw [eval_comp, eval_mul, eval_C, eval_X, div_eq_inv_mul]
  have hp' : P.natDegree < n+2 := by
    rw [hv]
    unfold P
    rw [natDegree_comp]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans_eq
      natDegree_X)).trans_eq (Nat.mul_one _)) hp
  have he' : ∀ i ∈ Icc 1 (n+2), P.eval (i:ℝ) = if i ≤ t+1 then 1 else 0 := by
    intro i hi
    rw [hv] at hi
    simp only [hh, he i hi, show 2*i ≤ N ↔ i ≤ t+1 by unfold t; omega]
  have hs := step_extrapolation ht N P hp' he'
  rw [hh, neg_div, div_self hx.ne', show N+n+1 = 2*N-1 by omega,
      show n+1 = N-1 by omega] at hs
  exact hs

/-- Absolute lower bound for every degree-<N polynomial realizing the half-grid step. -/
theorem step_lower {N : ℕ} (hN : 3 ≤ N) (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Finset.Icc 1 N, p.eval ((i:ℝ)/N) = if 2*i ≤ N then 1 else 0) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤ |p.eval (-1)| + 1 := by
  refine (step_lower_signed hN p hp he).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [abs_one] using abs_sub (p.eval (-1)) 1

end TriangleMoments.LagInterpolation
end
