import TriangleMoments.High.MeshBase

/-! A polynomial vanishing on the complete grid satisfies the
first-order recurrence of a falling factorial. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

variable {N n t : ℕ}

theorem mesh_delta_degree (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (taylor 1 p - p).natDegree < n := by
  by_cases hz : p = 0
  · simpa [hz] using hn
  by_cases hq : taylor 1 p - p = 0
  · rw [hq,natDegree_zero]
    exact hn
  have h := Polynomial.degree_sub_lt_left (degree_taylor p 1)
    (show taylor 1 p ≠ 0 by simpa using hz) (leadingCoeff_taylor 1 p)
  rw [degree_eq_natDegree hq,degree_taylor,degree_eq_natDegree hz] at h
  exact lt_of_lt_of_le (by exact_mod_cast h) hp

theorem mesh_roots (hn : 0 < n) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (he : ∀ i ∈ Icc 1 n, p.eval (i:ℝ) = 0) (x : ℝ) :
    (x-n)*p.eval (x+1) = x*p.eval x := by
  let q := X * (taylor 1 p - p) - C (n:ℝ) * taylor 1 p
  have hq : q.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_mul_le).trans
      rw [natDegree_X]
      have := mesh_delta_degree hn hp
      omega
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_taylor]
      exact hp
  have hv (y : ℝ) : q.eval y = (y-n)*p.eval (y+1)-y*p.eval y := by
    simp only [q,eval_mul,eval_sub,eval_X,eval_C,taylor_eval]
    ring
  have hz : q=0 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f:=fun i : Fin (n+1) => (i.val:ℝ))
    · intro i j hij
      apply Fin.ext
      change (i.val:ℝ) = (j.val:ℝ) at hij
      exact_mod_cast hij
    · intro i
      have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      rw [hv,eval_zero]
      have h1 : (↑i.val-(n:ℝ))*p.eval (i.val+1:ℝ) = 0 := by
        by_cases h : i.val=n
        · rw [h,sub_self,zero_mul]
        · rw [← Nat.cast_succ,he (i.val+1) (mem_Icc.mpr (by omega)),mul_zero]
      rw [h1]
      by_cases h : i.val=0
      · rw [h,Nat.cast_zero,zero_mul,sub_zero]
      · rw [he i.val (mem_Icc.mpr (by omega)),mul_zero,sub_zero]
    · rw [Fintype.card_fin,natDegree_zero,max_eq_left (Nat.zero_le _)]
      omega
  rw [← sub_eq_zero,← hv,hz,eval_zero]

/-- The ratio formula still applies to a cardinal polynomial after
restoring its missing linear factor. -/
theorem mesh_cardinal_shift (ht : t < n) (x : ℝ) :
    (x-n)*(x-t)*(cardinalStep (n-1) t).eval (x+1) =
      x*(x-(t+1))*(cardinalStep (n-1) t).eval x := by
  let p := (X-C ((t:ℝ)+1)) * cardinalStep (n-1) t
  have hp : p.natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    have h := cardinalStep_degree (show t ≤ n-1 by omega)
    omega
  have he (i : ℕ) (hi : i ∈ Icc 1 n) : p.eval (i:ℝ) = 0 := by
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    unfold p
    rw [Nat.cast_succ,eval_mul,eval_sub,eval_X,eval_C,
      cardinalStep_eval (show u ≤ n-1 by omega)]
    split
    · next h => rw [h,sub_self,zero_mul]
    · rw [mul_zero]
  have h := mesh_roots (by omega) hp he x
  simp only [p,eval_mul,eval_sub,eval_X,eval_C,add_sub_add_right_eq_sub] at h
  simpa only [mul_assoc] using h

end TriangleMoments.LagInterpolation
end
