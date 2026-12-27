import TriangleMoments.High.ReduceSupport

/-! Eliminate excess powers one at a time without leaving the original support. -/
noncomputable section
namespace TriangleMoments.Sparse
open Finset Polynomial CutKernel

variable {α : Type} [Fintype α]

private lemma step (x : α → ℝ) (p : ℝ[X]) (h : Fintype.card α < p.support.card) :
    ∃ q : ℝ[X], q.support ⊂ p.support ∧ mass q ≤ mass p ∧ ∀ i, q.eval (x i) = p.eval (x i) := by
  let v (s : ↥p.support) (i : α) := p.coeff s.val * x i ^ s.val
  let a (s : ↥p.support) := |p.coeff s.val|
  obtain ⟨w,hw,⟨u,hu⟩,ha,he⟩ := drop_term v a
    (fun s => abs_pos.mpr (mem_support_iff.mp s.property)) (by simpa using h)
  let q : ℝ[X] := ∑ s : ↥p.support, C (w s * p.coeff s.val) * X ^ s.val
  have zero (i : ℕ) (hi : ∀ s : ↥p.support, i = s.val → w s = 0) : q.coeff i = 0 := by
    unfold q
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro s _
    rw [coeff_C_mul_X_pow]
    split
    · next hh => rw [hi s hh,zero_mul]
    · rfl
  refine ⟨q, ⟨?_,?_⟩, ?_, fun i => ?_⟩
  · intro j hj
    by_contra hn
    exact mem_support_iff.mp hj (zero j fun s hs => (hn (hs.symm ▸ s.property)).elim)
  · intro hsub
    apply mem_support_iff.mp (hsub u.property)
    exact zero u.val (fun s hs => by rw [← Subtype.ext hs,hu])
  · apply (mass_sum _ _).trans
    apply le_trans _ (ha.trans_eq (sum_attach p.support fun i => |p.coeff i|))
    refine sum_le_sum fun s _ => ?_
    apply (mass_C_mul _ _).trans
    have hx : mass (X^s.val) ≤ 1 := by
      simpa only [one_mul,mass_one] using mass_X_pow (1:ℝ[X]) s.val
    apply (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans
    rw [mul_one,abs_mul,abs_of_nonneg (hw s)]
  · unfold q
    rw [eval_finsetSum,eval_eq_sum (p:=p),Polynomial.sum_def,← sum_attach p.support]
    simp only [eval_mul,eval_C,eval_pow,eval_X,mul_assoc]
    exact he i

/-- Sparse interpolation at an arbitrary finite list of points.
Coincident points are allowed. Only powers from the input can occur. -/
theorem compress (x : α → ℝ) (p : ℝ[X]) :
    ∃ q : ℝ[X], q.support ⊆ p.support ∧ q.support.card ≤ Fintype.card α ∧
      mass q ≤ mass p ∧ ∀ i, q.eval (x i) = p.eval (x i) := by
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rcases le_or_gt p.support.card (Fintype.card α) with hc|hc
    · exact ⟨p,Subset.rfl,hc,le_rfl,fun _ => rfl⟩
    obtain ⟨q,hq,hcost,he⟩ := step x p hc
    obtain ⟨u,hu,hcard,hm,hx⟩ := ih _ ((card_lt_card hq).trans_eq hn) q rfl
    exact ⟨u,hu.trans hq.1,hcard,hm.trans hcost,fun i => (hx i).trans (he i)⟩

end TriangleMoments.Sparse
end
