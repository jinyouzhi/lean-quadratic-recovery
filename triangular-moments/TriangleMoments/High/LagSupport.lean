import TriangleMoments.High.LagDecode

/-! Only the finite triangle of moment entries with order + lag < N
is read by the reconstruction rule. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N k t : ℕ}

private lemma product_linear (d : ℕ) (p : ℕ → ℝ[X])
    (hp : ∀ j, (p j).natDegree ≤ 1) :
    (∏ j ∈ range d, p j).natDegree ≤ d := by
  apply (natDegree_prod_le _ _).trans
  exact (sum_le_sum (fun j (_ : j ∈ range d) => hp j)).trans_eq (by simp)

theorem basis_order (ht : t ≤ order N k) :
    (basis N k t).natDegree ≤ order N k := by
  have hx : (C (N:ℝ)*X).natDegree ≤ 1 := by
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  rw [basis]
  apply natDegree_mul_le.trans
  apply le_trans _ (le_of_eq (Nat.add_sub_of_le ht))
  apply add_le_add
  · apply product_linear
    intro j
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le hx (by rw [natDegree_C]; norm_num)
  · apply product_linear
    intro j
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    exact max_le (by rw [natDegree_C]; norm_num) hx

theorem grid_order (N k : ℕ) (f : ℕ → ℝ) : (grid N k f).natDegree ≤ order N k := by
  rw [grid]
  apply natDegree_sum_le_of_forall_le
  intro t ht
  exact (natDegree_C_mul_le _ _).trans (basis_order (Nat.lt_succ_iff.mp (mem_range.mp ht)))

/-- Agreement on the finite observation triangle suffices for every
choice of weights. The two arbitrary real arrays need not be realizable. -/
theorem decode_congr (f : ℕ → ℕ → ℝ) {X Y : Kernel}
    (h : ∀ s k, s+k < N → X s k = Y s k) : decode N f X = decode N f Y := by
  rw [decode, decode]
  refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
  have hv := (le_natDegree_of_ne_zero (mem_support_iff.mp hs)).trans (grid_order _ _ _)
  have hh := mem_range.mp hk
  unfold order at hv
  rw [h s k (by omega)]

theorem rule_congr (q : ℝ) (f : ℕ → ℕ → ℝ) {c d : Codes}
    (h : ∀ s k, s+k < N → c s k = d s k) : rule N q f c = rule N q f d :=
  decode_congr f (fun s k hk => by simp only [h s k hk])

end TriangleMoments.LagInterpolation
end
