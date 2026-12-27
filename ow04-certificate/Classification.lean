import Reduction

/-! The only unavoidable ambiguity for nonnegative signals is a swap
on a pair of coordinates. All results in this file apply to arbitrary
finite signed-sum tables satisfying the recovery hypothesis. -/

namespace OW04Local
open Finset
noncomputable section

variable {D C : Row} {M : Finset Row} {w v : Vec} {i j : ℕ}

/-- Both inputs vanish off the same pair inside D, and exchange their
two values. A value may be zero, so the positive supports can differ. -/
def twoSwap (D : Row) (w v : Vec) : Prop :=
  ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧
    (∀ k ∈ D, k ≠ i → k ≠ j → w k = 0 ∧ v k = 0) ∧ w i = v j ∧ w j = v i

private lemma lin_pair (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hw : ∀ k ∈ D, k ≠ i → k ≠ j → w k = 0) (U : Row) :
    lin D U w = (if i ∈ U then -w i else w i) + (if j ∈ U then -w j else w j) := by
  have hs : ({i,j} : Row) ⊆ D := insert_subset hi (singleton_subset_iff.mpr hj)
  unfold lin
  rw [← sum_subset hs, sum_pair hne]
  intro k hk hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  simp [hw k hk hn.1 hn.2]

private lemma sq_pair (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hw : ∀ k ∈ D, k ≠ i → k ≠ j → w k = 0) (U : Row) :
    lin D U w ^ 2 =
      if (i ∈ U ↔ j ∈ U) then (w i + w j)^2 else (w i - w j)^2 := by
  rw [lin_pair hi hj hne hw]
  by_cases h₁ : i ∈ U <;> by_cases h₂ : j ∈ U <;> simp [h₁,h₂] <;> ring

/-- A two-point swap preserves every squared row, even with no erasure
and without sign restrictions on the two input values. -/
theorem swap_invisible (hs : twoSwap D w v) (U : Row) :
    lin D U w ^ 2 = lin D U v ^ 2 := by
  obtain ⟨i,hi,j,hj,hne,hz,h₁,h₂⟩ := hs
  rw [sq_pair hi hj hne (fun k hk a b => (hz k hk a b).1),
      sq_pair hi hj hne (fun k hk a b => (hz k hk a b).2), h₁, h₂]
  split <;> ring

/-- Taking the empty set of balanced rows in the recovery criterion
gives ordinary linear injectivity of the surviving measurements. -/
theorem full_after_erasure (hD : 3 ≤ D.card) (h : recovers D M) (hC : C ∈ M) :
    fullOn D D (M.erase C) := by
  have hb : balances D D ∅ :=
    ⟨fun _ => 1, fun _ _ => zero_le_one, fun _ hk => iff_of_true hk zero_lt_one,
      fun _ hu => False.elim (notMem_empty _ hu)⟩
  simpa only [sdiff_empty] using
    (recovery_iff.mp h) C hC ∅ (empty_subset _) D Subset.rfl hD hb

/-- Linear injectivity guarantees both sign patterns for every pair:
a row measuring their sum and a row measuring their difference, up to sign. -/
theorem pair_rows (hf : fullOn D D M) (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j) :
    (∃ U ∈ M, i ∈ U ↔ j ∈ U) ∧ (∃ U ∈ M, i ∈ U ↔ j ∉ U) := by
  have witness (t : ℝ) :
      ∃ U ∈ M, (if i ∈ U then (-1:ℝ) else 1) + (if j ∈ U then -t else t) ≠ 0 := by
    let d : Vec := fun k => if k = i then 1 else if k = j then t else 0
    have hd : ∀ k ∈ D, k ≠ i → k ≠ j → d k = 0 := by
      intro k _ hki hkj
      simp [d,hki,hkj]
    by_contra! hall
    have hi' : d i = 0 := by
      refine hf d (fun _ hk hn => False.elim (hn hk)) ?_ i hi
      intro U hu
      rw [lin_pair hi hj hne hd]
      simpa [d,hne.symm] using hall U hu
    simp [d] at hi'
  constructor
  · obtain ⟨U,hu,ht⟩ := witness 1
    refine ⟨U,hu,?_⟩
    by_cases h₁ : i ∈ U <;> by_cases h₂ : j ∈ U <;> simp_all only <;> norm_num at *
  · obtain ⟨U,hu,ht⟩ := witness (-1)
    refine ⟨U,hu,?_⟩
    by_cases h₁ : i ∈ U <;> by_cases h₂ : j ∈ U <;> simp_all only <;> norm_num at *

/-- If the union of the positive supports has at least three points, use
the two mixtures 2w+v and w+2v to bring both signals into the recovery
class without changing the coincidence of the squared observations. -/
theorem recover_of_large_sum (h : recovers D M) (hC : C ∈ M)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (he : ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2)
    (hm : 3 ≤ (D.filter fun i => 0 < w i + v i).card) : ∀ i ∈ D, w i = v i := by
  have hg (z : Vec) (hz : ∀ i ∈ D, 0 ≤ z i) : good D (w + v + z) := by
    refine ⟨fun i hi => add_nonneg (add_nonneg (hw i hi) (hv i hi)) (hz i hi),
      hm.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,add_pos_of_pos_of_nonneg hp (hz i hi)⟩
  have hh : ∀ U ∈ M.erase C, lin D U (w+v+w)^2 = lin D U (w+v+v)^2 := by
    intro U hu
    simp only [lin_add]
    nlinarith only [he U hu]
  intro i hi
  exact add_left_cancel (h C hC _ _ (hg w hw) (hg v hv) hh i hi :
    (w+v) i + w i = (w+v) i + v i)

/-- Full linear rank suffices for the sparse part of the classification. -/
theorem sparse_collision (hD : 3 ≤ D.card) (hf : fullOn D D M)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (he : ∀ U ∈ M, lin D U w ^ 2 = lin D U v ^ 2)
    (hm : ¬ 3 ≤ (D.filter fun i => 0 < w i + v i).card) :
    (∀ i ∈ D, w i = v i) ∨ twoSwap D w v := by
  let T := D.filter fun i => 0 < w i + v i
  change ¬ 3 ≤ T.card at hm
  obtain ⟨P,hTP,hPD,hP⟩ :=
    exists_subsuperset_card_eq (show T ⊆ D from filter_subset _ _)
      (by omega : T.card ≤ 2) (by omega : 2 ≤ D.card)
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hP
  have hi := hPD (mem_insert_self i {j})
  have hj := hPD (mem_insert_of_mem (mem_singleton_self j))
  have hz : ∀ k ∈ D, k ≠ i → k ≠ j → w k = 0 ∧ v k = 0 := by
    intro k hk hki hkj
    have hzero : w k + v k ≤ 0 := by
      apply le_of_not_gt
      intro hp
      have hmem := hTP (mem_filter.mpr ⟨hk,hp⟩)
      simp [hki,hkj] at hmem
    constructor <;> linarith only [hw k hk,hv k hk,hzero]
  have hsq (U : Row) (hu : U ∈ M) := he U hu
  simp_rw [sq_pair hi hj hne (fun k hk a b => (hz k hk a b).1),
    sq_pair hi hj hne (fun k hk a b => (hz k hk a b).2)] at hsq
  obtain ⟨⟨U,hu,hu'⟩,⟨V,hmv,hv'⟩⟩ :=
    pair_rows hf hi hj hne
  have hsum := hsq U hu
  rw [ite_eq_left hu',ite_eq_left hu'] at hsum
  have hdif := hsq V hmv
  have hsep : ¬ (i ∈ V ↔ j ∈ V) := by tauto
  rw [ite_eq_right hsep,ite_eq_right hsep] at hdif
  have hs : w i + w j = v i + v j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsum with hpos|hneg
    · exact hpos
    linarith only [hneg,hw i hi,hw j hj,hv i hi,hv j hj]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdif with hd|hd
  · left
    intro k hk
    by_cases hki : k = i
    · subst k
      linarith only [hd,hs]
    by_cases hkj : k = j
    · subst k
      linarith only [hd,hs]
    obtain ⟨hwk,hvk⟩ := hz k hk hki hkj
    exact hwk.trans hvk.symm
  · exact Or.inr ⟨i,hi,j,hj,hne,hz,by linarith only [hs,hd],by linarith only [hs,hd]⟩

/-- For a recovering table, two nonnegative signals with equal surviving
data either coincide on D or differ by a swap on at most two points. -/
theorem nonnegative_collision_iff (hD : 3 ≤ D.card) (h : recovers D M) (hC : C ∈ M)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i) :
    (∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2) ↔
      (∀ i ∈ D, w i = v i) ∨ twoSwap D w v := by
  constructor
  · intro he
    let T := D.filter fun i => 0 < w i + v i
    by_cases hm : 3 ≤ T.card
    · exact Or.inl (recover_of_large_sum h hC hw hv he hm)
    exact sparse_collision hD (full_after_erasure hD h hC) hw hv he hm
  · rintro (he|hs) U _
    · have hu : lin D U w = lin D U v := by
        refine sum_congr rfl fun k hk => ?_
        rw [he k hk]
      rw [hu]
    exact swap_invisible hs U

/-- Recovery on the original class is equivalent to this description
of every nonnegative fiber after each allowed row erasure. -/
theorem recovers_iff_swaps (hD : 3 ≤ D.card) :
    recovers D M ↔ ∀ C ∈ M, ∀ w v : Vec, (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
      ((∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2) ↔
        (∀ i ∈ D, w i = v i) ∨ twoSwap D w v) := by
  constructor
  · exact fun h _ hC _ _ hw hv => nonnegative_collision_iff hD h hC hw hv
  intro h C hC w v hw hv he
  rcases (h C hC w v hw.1 hv.1).mp he with eq|⟨i,hi,j,hj,hne,hz,_⟩
  · exact eq
  have hsub : (D.filter fun k => 0 < w k) ⊆ ({i,j} : Row) := by
    intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    by_contra hout
    simp only [mem_insert,mem_singleton,not_or] at hout
    exact hp.ne' (hz k hk hout.1 hout.2).1
  have hf := hw.2.trans (card_le_card hsub)
  rw [card_pair hne] at hf
  omega

end
end OW04Local
