import TriangleMoments.High.Mesh

/-! Lagrange interpolation on columns 1 to n. A common normalization
also gives a uniform bound for every individual cardinal coefficient. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial Moments

variable {n N k i s t : ℕ}

theorem mesh_degree (hn : 0 < n) (f : ℕ → ℝ) : (mesh n f).natDegree < n := by
  apply Nat.lt_of_le_of_lt _ (show n-1 < n by omega)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans
    (cardinalStep_degree (show j ≤ n-1 from by have := mem_range.mp hj; omega))

theorem mesh_eval (f : ℕ → ℝ) (hi : i ∈ Icc 1 n) :
    (mesh n f).eval (i:ℝ) = f i := by
  obtain ⟨hi,hn⟩ := mem_Icc.mp hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [mesh,eval_finsetSum, Nat.cast_succ]
  simp only [eval_mul,eval_C,cardinalStep_eval (show j ≤ n-1 by omega)]
  simp [mul_ite,mem_range,show j<n by omega]

theorem mesh_ext {p q : ℝ[X]} (hp : p.natDegree < n) (hq : q.natDegree < n)
    (h : ∀ i ∈ Icc 1 n, p.eval (i:ℝ) = q.eval (i:ℝ)) : p=q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun i : Fin n => (i.val:ℝ) + 1)
  · intro i j hij
    apply Fin.ext
    exact_mod_cast (add_right_cancel hij)
  · intro i
    rw [← Nat.cast_succ]
    exact h _ (mem_Icc.mpr ⟨by omega,i.isLt⟩)
  · rw [Fintype.card_fin]
    exact max_lt hp hq

theorem mesh_scale_pos (hN : 0 < N) : 0 < meshScale N := by unfold meshScale; positivity

theorem mesh_affine_degree {p : ℝ[X]} (hp : p.natDegree < n) (a b : ℝ) :
    (p.comp (C a * (X+C b))).natDegree < n := by
  rw [natDegree_comp]
  have h : (C a * (X+C b)).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans
    ((natDegree_add_le _ _).trans (by simp))
  exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _)) hp

theorem mesh_basis (hk : k < N) (ht : t < N-k) :
    cardinalStep (N-k-1) t =
      (basis N k t).comp (C (N:ℝ)⁻¹ * (X+C ((k:ℝ)/2))) := by
  have hh : t ≤ order N k := by unfold order; omega
  apply mesh_ext (n:=N-k)
    (Nat.lt_of_le_of_lt (cardinalStep_degree (by omega)) (by omega))
    (mesh_affine_degree ((basis_order hh).trans_lt (by unfold order; omega)) _ _)
  intro i hi
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [eval_comp,eval_mul,eval_C,eval_add,eval_X,eval_C]
  have he : (N:ℝ)⁻¹ * (↑(u.succ) + k/2) = Moments.midpoint N k (u+1) := by
    unfold Moments.midpoint
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    field_simp
  rw [he,basis_eval hk (show u ≤ order N k by unfold order; omega), Nat.cast_succ,
    cardinalStep_eval (by omega)]

theorem mesh_point (hk : k < N) (hs : s ≤ N) :
    |(N:ℝ)⁻¹ * (-(N:ℝ) + s + k/2)| ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (k:ℝ) ≤ N := by exact_mod_cast hk.le
  have h2 : (s:ℝ) ≤ N := by exact_mod_cast hs
  rw [← div_eq_inv_mul,abs_div,abs_of_pos hn,div_le_one hn,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) s, Nat.cast_nonneg (α:=ℝ) k]

theorem cardinal_mesh_bound (hk : k < N) (ht : t < N-k) (hs : s ≤ N) :
    |(cardinalStep (N-k-1) t).eval (-(N:ℝ)+s)| ≤ meshScale N := by
  have hh : t ≤ order N k := by unfold order; omega
  rw [mesh_basis hk ht, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_C]
  apply (mass_eval _ (mesh_point hk hs)).trans
  apply (basis_mass hk hh).trans
  have h1 : (2*N).choose (order N k) ≤ (2*N).choose N :=
    by simpa using Nat.choose_le_middle (order N k) (2*N)
  have h2 := (Nat.choose_le_choose t (show order N k ≤ N-1 by unfold order; omega)).trans
    (Nat.choose_le_middle _ _)
  apply le_trans _ ((le_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))).mpr (central_product_upper_one N))
  exact_mod_cast Nat.mul_le_mul h1 h2

end TriangleMoments.LagInterpolation
end
