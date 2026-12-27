import RowStability

/-! Replacing, rather than supplementing, the new signed rows.
The same strictly increasing linear ramp is added to each of them.
The transfer uses rank only on faces on which some old rows can balance. -/
namespace OW04Local
open Finset
noncomputable section

variable {D C : Row} {M J : Finset Row} {w v : Vec} {t : ℝ}

def liftRow (t : ℝ) (U : Row) (i : ℕ) : ℝ := rowSigns U i + t*((i:ℝ)+1)

theorem liftRow_pos (ht : 2 < t) (U : Row) (i : ℕ) : 0 < liftRow t U i := by
  have hx := mul_nonneg (by linarith : 0 ≤ t) (Nat.cast_nonneg (α:=ℝ) i)
  unfold liftRow rowSigns
  split <;> linarith

theorem liftRow_strict (ht : 2 < t) (U : Row) : StrictMono (liftRow t U) := by
  intro i j hij
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  have hx := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t)
  unfold liftRow rowSigns
  split <;> split <;> linarith

theorem liftRow_separates (ht : 2 < t) (U : Row) {i j : ℕ} (hij : i ≠ j) :
    liftRow t U i ^ 2 ≠ liftRow t U j ^ 2 := by
  intro eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact hij ((liftRow_strict ht U).injective e)
  linarith [liftRow_pos ht U i,liftRow_pos ht U j]

theorem liftRow_linear (D U : Row) (w : Vec) (t : ℝ) :
    weighted D (liftRow t U) w =
      lin D U w + t * ∑ i ∈ D, ((i:ℝ)+1)*w i := by
  rw [← signs_weighted, weighted,weighted,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold liftRow
  ring

private lemma lift_zero (ht : 2 < t)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (eq : weighted D (liftRow t C) w ^ 2 = weighted D (liftRow t C) v ^ 2) :
    lin D C (w-v) + t * ∑ i ∈ D, ((i:ℝ)+1)*(w-v) i = 0 := by
  have pos (a : Vec) (ha : ∀ i ∈ D, 0 ≤ a i) : 0 ≤ weighted D (liftRow t C) a :=
    sum_nonneg fun i hi => mul_nonneg (liftRow_pos ht C i).le (ha i hi)
  rw [← liftRow_linear]
  simp only [weighted,Pi.sub_apply,mul_sub,sum_sub_distrib]
  change weighted D (liftRow t C) w - weighted D (liftRow t C) v = 0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact sub_eq_zero.mpr e
  linarith only [e,pos w hw,pos v hv]

/-- A sufficient rank condition for the transfer. It can be used with
arbitrary integer signed rows, with no genericity assumption on the signals. -/
def keepsRanks (D : Row) (R J : Finset Row) (t : ℝ) : Prop :=
  ∀ T ⊆ D, 3 ≤ T.card → ∀ S ⊆ R, fullOn D T S →
    ∀ d : Vec, (∀ i ∈ D, i ∉ T → d i = 0) →
      (∀ U ∈ S, lin D U d + (if U ∈ J then t * ∑ i ∈ D, ((i:ℝ)+1)*d i else 0) = 0) →
      ∀ i ∈ D, d i = 0

private theorem lift_large (h : recovers D (M ∪ J)) (hc : C ∈ M ∪ J)
    (ht : 2 < t) (hk : keepsRanks D (M ∪ J) J t)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (base : ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2)
    (extra : ∀ U ∈ J.erase C,
      weighted D (liftRow t U) w ^ 2 = weighted D (liftRow t U) v ^ 2)
    (hm : 3 ≤ (D.filter fun i => 0 < w i + v i).card) : ∀ i ∈ D, w i = v i := by
  classical
  let T := D.filter fun i => 0 < w i + v i
  let F := (M.erase C).filter fun U => lin D U w ≠ lin D U v
  have hT : T ⊆ D := filter_subset _ _
  have hF : F ⊆ (M ∪ J).erase C := by
    intro U hu
    obtain ⟨hne,hU⟩ := mem_erase.mp (mem_filter.mp hu).1
    exact mem_erase.mpr ⟨hne,mem_union_left J hU⟩
  have hbal : balances D T F := by
    refine ⟨w+v,fun i hi => add_nonneg (hw i hi) (hv i hi),
      fun i hi => by simp [T,hi],?_⟩
    intro U hu
    obtain ⟨hU,hne⟩ := mem_filter.mp hu
    rw [lin_add]
    exact eq_neg_iff_add_eq_zero.mp
      ((sq_eq_sq_iff_eq_or_eq_neg.mp (base U hU)).resolve_left hne)
  have hf := (recovery_iff.mp h) C hc F hF T hT hm hbal
  have hd : ∀ i ∈ D, i ∉ T → (w-v) i = 0 := by
    intro i hi hn
    have h0 : w i + v i ≤ 0 := le_of_not_gt fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)
    simp only [Pi.sub_apply]
    linarith [hw i hi,hv i hi]
  have sub : (M ∪ J).erase C \ F ⊆ M ∪ J :=
    (sdiff_subset).trans (erase_subset _ _)
  have hh := hk T hT hm _ sub hf (w-v) hd
  suffices hz : ∀ i ∈ D, (w-v) i = 0 from fun i hi => sub_eq_zero.mp (hz i hi)
  apply hh
  intro U hu
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
  obtain ⟨hne,hU⟩ := mem_erase.mp h₁
  by_cases hj : U ∈ J
  · rw [ite_eq_left hj]
    exact lift_zero ht hw hv (extra U (mem_erase.mpr ⟨hne,hj⟩))
  rw [ite_eq_right hj,add_zero,lin_sub,sub_eq_zero]
  by_contra hdif
  exact h₂ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,(mem_union.mp hU).resolve_right hj⟩,hdif⟩)

private theorem lift_sparse (hD : 3 ≤ D.card) (hf : fullOn D D (M.erase C))
    (ht : 2 < t) (hj : 2 ≤ J.card)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i)
    (base : ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2)
    (extra : ∀ U ∈ J.erase C,
      weighted D (liftRow t U) w ^ 2 = weighted D (liftRow t U) v ^ 2)
    (hm : ¬ 3 ≤ (D.filter fun i => 0 < w i + v i).card) : ∀ i ∈ D, w i = v i := by
  rcases sparse_collision hD hf hw hv base hm with eq|hs
  · exact eq
  obtain ⟨i,hi,j,hj',hne,hz,hi',hj''⟩ := hs
  have hn : (J.erase C).Nonempty := by
    rw [← card_pos]
    by_cases hc : C ∈ J
    · rw [card_erase_of_mem hc]
      omega
    rw [erase_eq_of_notMem hc]
    omega
  obtain ⟨U,hu⟩ := hn
  have hg := swap_square_gap hi hj' hne hz hi' hj'' (liftRow t U)
  rw [extra U hu,sub_self] at hg
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_left
    (sub_ne_zero.mpr (liftRow_separates ht U hne)))
  have heq : w i = w j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with eq|eq
    · exact eq
    linarith only [hw i hi,hw j hj',eq]
  intro x hx
  by_cases a : x = i
  · subst x
    exact heq.trans hj''
  by_cases b : x = j
  · subst x
    exact heq.symm.trans hi'
  exact (hz x hx a b).1.trans (hz x hx a b).2.symm

/-- Keep the old rows, replace each new row by a positive one, and
obtain recovery on the entire nonnegative orthant with the same row count. -/
theorem lift_recovers (hD : 3 ≤ D.card) (hj : 2 ≤ J.card)
    (hf : ∀ C : Row, fullOn D D (M.erase C)) (h : recovers D (M ∪ J))
    (ht : 2 < t) (hk : keepsRanks D (M ∪ J) J t) :
    augmentedRecovers D M J (liftRow t) := by
  intro e he w v hw hv base extra
  let C := Sum.elim id id e
  have hc : C ∈ M ∪ J := by
    rcases mem_disjSum.mp he with ⟨U,hu,rfl⟩ | ⟨U,hu,rfl⟩
    · exact mem_union_left J hu
    · exact mem_union_right M hu
  have hb : ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2 := by
    intro U hu
    obtain ⟨hne,hU⟩ := mem_erase.mp hu
    exact base U hU (fun eq => hne (congrArg (Sum.elim id id) eq))
  have ha : ∀ U ∈ J.erase C,
      weighted D (liftRow t U) w ^ 2 = weighted D (liftRow t U) v ^ 2 := by
    intro U hu
    obtain ⟨hne,hU⟩ := mem_erase.mp hu
    exact extra U hU (fun eq => hne (congrArg (Sum.elim id id) eq))
  by_cases hm : 3 ≤ (D.filter fun i => 0 < w i + v i).card
  · exact lift_large h hc ht hk hw hv hb ha hm
  exact lift_sparse hD (hf C) ht hj hw hv hb ha hm

end
end OW04Local
