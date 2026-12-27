import Classification

/-! Recovery of every nonnegative signal after adding squared linear
measurements. The added rows have independent labels so that repeated
measurements can be erased separately. Their coefficients may be signed. -/

namespace OW04Local
open Finset
noncomputable section

variable {ι : Type*} {D : Row} {M : Finset Row} {J : Finset ι} {A : ι → Vec}
variable {w v : Vec} {i j : ℕ}

/-- A real linear measurement, before squaring. -/
def weighted (D : Row) (a w : Vec) : ℝ := ∑ x ∈ D, a x * w x

/-- Erase one index from the disjoint union of the original table and
the added family. Either kind of measurement can be erased. -/
def augmentedRecovers (D : Row) (M : Finset Row) (J : Finset ι) (A : ι → Vec) : Prop :=
  ∀ e ∈ M.disjSum J, ∀ w v : Vec, (∀ x ∈ D, 0 ≤ w x) → (∀ x ∈ D, 0 ≤ v x) →
    (∀ U ∈ M, Sum.inl U ≠ e → lin D U w ^ 2 = lin D U v ^ 2) →
    (∀ k ∈ J, Sum.inr k ≠ e → weighted D (A k) w ^ 2 = weighted D (A k) v ^ 2) →
    ∀ x ∈ D, w x = v x

/-- The two distinguishing indices may depend on the coordinate pair. -/
def separatesTwice (D : Row) (J : Finset ι) (A : ι → Vec) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∃ k ∈ J, ∃ l ∈ J,
    k ≠ l ∧ A k i ^ 2 ≠ A k j ^ 2 ∧ A l i ^ 2 ≠ A l j ^ 2

private lemma weighted_pair (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hw : ∀ x ∈ D, x ≠ i → x ≠ j → w x = 0) (a : Vec) :
    weighted D a w = a i * w i + a j * w j := by
  have hs : ({i,j} : Row) ⊆ D := insert_subset hi (singleton_subset_iff.mpr hj)
  unfold weighted
  rw [← sum_subset hs, sum_pair hne]
  intro x hx hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  rw [hw x hx hn.1 hn.2, mul_zero]

/-- A swap cancels the cross term exactly, including for signed coefficients. -/
theorem swap_square_gap (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hz : ∀ x ∈ D, x ≠ i → x ≠ j → w x = 0 ∧ v x = 0)
    (hi' : w i = v j) (hj' : w j = v i) (a : Vec) :
    weighted D a w ^ 2 - weighted D a v ^ 2 =
      (a i ^ 2 - a j ^ 2) * (w i ^ 2 - w j ^ 2) := by
  rw [weighted_pair hi hj hne (fun x hx hxi hxj => (hz x hx hxi hxj).1),
    weighted_pair hi hj hne (fun x hx hxi hxj => (hz x hx hxi hxj).2), hi', hj']
  ring

private def impulse (i : ℕ) : Vec := fun x => if x = i then 1 else 0

private lemma weighted_impulse (hi : i ∈ D) (a : Vec) :
    weighted D a (impulse i) = a i := by
  simp [weighted,impulse,hi]

/-- Unit point masses require a surviving distinguishing row after each
deletion, without any recovery hypothesis on the original table. -/
theorem needs_separation (hM : M.Nonempty) (h : augmentedRecovers D M J A) :
    separatesTwice D J A := by
  intro i hi j hj hne
  have hswap : twoSwap D (impulse i) (impulse j) := by
    refine ⟨i,hi,j,hj,hne,?_,by simp [impulse],by simp [impulse,hne,hne.symm]⟩
    intro x _ hxi hxj
    simp [impulse,hxi,hxj]
  have hp (u x : ℕ) (_hx : x ∈ D) : 0 ≤ impulse u x := by
    unfold impulse
    split <;> norm_num
  have survive (e : Row ⊕ ι) (he : e ∈ M.disjSum J) :
      ∃ k ∈ J, Sum.inr k ≠ e ∧ A k i ^ 2 ≠ A k j ^ 2 := by
    by_contra! hall
    have ha : ∀ k ∈ J, Sum.inr k ≠ e →
        weighted D (A k) (impulse i) ^ 2 = weighted D (A k) (impulse j) ^ 2 := by
      intro k hk hk'
      rw [weighted_impulse hi, weighted_impulse hj]
      exact hall k hk hk'
    have ht := h e he _ _ (hp i) (hp j) (fun U _ _ => swap_invisible hswap U) ha i hi
    simp [impulse,hne] at ht
  obtain ⟨U,hU⟩ := hM
  obtain ⟨k,hk,_,hki⟩ := survive (Sum.inl U) (by simp [hU])
  obtain ⟨l,hl,hne',hli⟩ := survive (Sum.inr k) (by simp [hk])
  exact ⟨k,hk,l,hl,fun he => hne' (congrArg Sum.inr he.symm),hki,hli⟩

/-- Once the base table recovers signals with three positive entries,
one of the two extra distinguishing measurements always survives. -/
theorem augmented_of_separation (hD : 3 ≤ D.card) (hM : M.Nonempty)
    (h : recovers D M) (hsep : separatesTwice D J A) :
    augmentedRecovers D M J A := by
  intro e he w v hw hv base extra
  obtain ⟨C,hC,hb⟩ : ∃ C ∈ M, ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2 := by
    rcases mem_disjSum.mp he with ⟨C,hC,rfl⟩ | ⟨k,_,rfl⟩
    · refine ⟨C,hC,fun U hu => ?_⟩
      obtain ⟨hne,hu⟩ := mem_erase.mp hu
      exact base U hu (fun heq => hne (Sum.inl.inj heq))
    obtain ⟨C,hC⟩ := hM
    exact ⟨C,hC,fun U hu => base U (mem_erase.mp hu).2 (by simp)⟩
  rcases (nonnegative_collision_iff hD h hC hw hv).mp hb with heq|hswap
  · exact heq
  obtain ⟨i,hi,j,hj,hne,hz,hi',hj'⟩ := hswap
  obtain ⟨k,hk,l,hl,hkl,hki,hli⟩ := hsep i hi j hj hne
  obtain ⟨t,ht,ht',hdet⟩ : ∃ t ∈ J, Sum.inr t ≠ e ∧ A t i ^ 2 ≠ A t j ^ 2 := by
    by_cases her : Sum.inr k = e
    · exact ⟨l,hl,fun heq => hkl (Sum.inr.inj (her.trans heq.symm)),hli⟩
    exact ⟨k,hk,her,hki⟩
  have hg := swap_square_gap hi hj hne hz hi' hj' (A t)
  rw [extra t ht ht',sub_self] at hg
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_left (sub_ne_zero.mpr hdet))
  have heq : w i = w j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq|heq
    · exact heq
    linarith only [hw i hi,hw j hj,heq]
  intro x hx
  by_cases hxi : x = i
  · exact hxi.symm ▸ heq.trans hj'
  by_cases hxj : x = j
  · exact hxj.symm ▸ heq.symm.trans hi'
  obtain ⟨hwx,hvx⟩ := hz x hx hxi hxj
  exact hwx.trans hvx.symm

/-- Exact single-erasure criterion for an arbitrary finite augmentation. -/
theorem augmented_iff (hD : 3 ≤ D.card) (hM : M.Nonempty) (h : recovers D M) :
    augmentedRecovers D M J A ↔ separatesTwice D J A :=
  ⟨needs_separation hM, augmented_of_separation hD hM h⟩

/-- At least two added labels are necessary whenever there are two points. -/
theorem two_rows_necessary (hD : 2 ≤ D.card) (hM : M.Nonempty)
    (h : augmentedRecovers D M J A) : 2 ≤ J.card := by
  classical
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq hD
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hc
  obtain ⟨k,hk,l,hl,hkl,_⟩ := needs_separation hM h i (hP (mem_insert_self i {j}))
    j (hP (mem_insert_of_mem (mem_singleton_self j))) hne
  have ht := card_le_card (insert_subset hk (singleton_subset_iff.mpr hl))
  rwa [card_pair hkl] at ht

theorem one_row_impossible (hD : 2 ≤ D.card) (hM : M.Nonempty) (k : ι) (A : ι → Vec) :
    ¬ augmentedRecovers D M {k} A := by
  intro h
  have hh := two_rows_necessary hD hM h
  rw [card_singleton] at hh
  omega

/-- Two concrete, distinct measurements indexed by false and true. -/
def ramps (k : Bool) (x : ℕ) : ℝ := (x:ℝ) + if k then 2 else 1

theorem ramps_separate (D : Row) : separatesTwice D univ ramps := by
  intro i _ j _ hne
  have hinj (k : Bool) : ramps k i ^ 2 ≠ ramps k j ^ 2 := by
    intro he
    have hp : ∀ x : ℕ, 0 < ramps k x := by
      intro x
      unfold ramps
      split <;> positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · unfold ramps at he
      exact hne (Nat.cast_injective (R:=ℝ) (add_right_cancel he))
    linarith only [hp i,hp j,he]
  exact ⟨false,mem_univ _,true,mem_univ _,Bool.false_ne_true,hinj _,hinj _⟩

/-- The two ramps x+1 and x+2 attain the optimal number of added rows. -/
theorem two_ramps (hD : 3 ≤ D.card) (hM : M.Nonempty) (h : recovers D M) :
    augmentedRecovers D M univ ramps :=
  (augmented_iff hD hM h).mpr (ramps_separate D)

end
end OW04Local
