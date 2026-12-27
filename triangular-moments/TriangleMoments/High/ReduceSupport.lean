import TriangleMoments.Estimator.Mass

/-! Sparse interpolation with no increase of the coefficient ℓ¹ norm.
The input polynomial may use an arbitrary finite set of nonnegative orders. -/
noncomputable section
namespace TriangleMoments.Sparse
open Finset Polynomial CutKernel

variable {ι α : Type} [Fintype ι] [Fintype α]

private lemma direction (v : ι → α → ℝ) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hn : Fintype.card α < Fintype.card ι) :
    ∃ g : ι → ℝ, (∑ i, g i • v i) = 0 ∧ (0 ≤ ∑ i, g i * a i) ∧ ∃ i, 0 < g i := by
  have h : ¬LinearIndependent ℝ v := by
    intro hu
    have hc := hu.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    exact hn.not_ge hc
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  have aux (f : ι → ℝ) (hne : f i ≠ 0)
      (hs : 0 ≤ ∑ j, f j * a j) : ∃ j, 0 < f j := by
    by_contra! hn'
    have hu : f i < 0 := lt_of_le_of_ne (hn' i) hne
    exact hs.not_gt (sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn' j) (ha j).le)
      ⟨i,mem_univ i,mul_neg_of_neg_of_pos hu (ha i)⟩)
  rcases le_total 0 (∑ j, g j * a j) with hs|hs
  · exact ⟨g,hg,hs,aux g hi hs⟩
  · have he : ∑ j, (-g j) • v j = 0 := by simp only [neg_smul,sum_neg_distrib,hg,neg_zero]
    have hs' : 0 ≤ ∑ j, (-g j) * a j := by simpa only [neg_mul,sum_neg_distrib,neg_nonneg] using hs
    exact ⟨fun j => -g j,he,hs',aux (fun j => -g j) (neg_ne_zero.mpr hi) hs'⟩

/-- Scale the terms of a dependent sum by nonnegative numbers. Preserve
every component of the sum, kill one term, and do not increase total cost. -/
theorem drop_term (v : ι → α → ℝ) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hn : Fintype.card α < Fintype.card ι) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, w i = 0) ∧
      (∑ i, w i * a i) ≤ ∑ i, a i ∧
      ∀ j, (∑ i, w i * v i j) = ∑ i, v i j := by
  obtain ⟨g,hg,hs,i,hi⟩ := direction v a ha hn
  obtain ⟨m,_,hm⟩ := exists_max_image univ g ⟨i,mem_univ i⟩
  have h : 0 < g m := hi.trans_le (hm _ (mem_univ i))
  refine ⟨fun i => 1 - g i / g m, fun i =>
    sub_nonneg.mpr ((div_le_one h).mpr (hm _ (mem_univ i))), ⟨m,by simp only [div_self h.ne',sub_self]⟩,
    ?_,fun j => ?_⟩
  · simp only [sub_mul,one_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div]
    exact sub_le_self _ (div_nonneg hs h.le)
  · have he := congrFun hg j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    simp only [sub_mul,one_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div,he,zero_div,sub_zero]

end TriangleMoments.Sparse
end
