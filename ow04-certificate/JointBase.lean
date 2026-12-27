import Transfer
import Frozen

/-! The 181-row instance before the three repairs. This module uses
owDouble and owCollision from the-little-bee's OW01 certificate. -/
namespace OW04Local
open Finset
noncomputable section

namespace Example171

def original := (range 181).image ouRow

theorem original_size : original.card = 181 := by
  rw [original,card_image_of_injOn,card_range]
  intro i hi j hj eq
  apply ouInj i j _ _ eq
  · have := mem_range.mp hi
    omega
  · have := mem_range.mp hj
    omega

theorem original_nonempty : original.Nonempty := card_pos.mp (by rw [original_size]; decide)

theorem original_union : original ∪ owThree = OwTarget.table := by
  rw [OwTarget.table,OwTarget.table_match,owRows184]
  rfl

theorem original_rank (C : Row) :
    fullOn OwTarget.D OwTarget.D (original.erase C) := by
  have h : ∀ V ∈ original, fullOn OwTarget.D OwTarget.D (original.erase V) := by
    intro V hV
    have hne : ouRow 181 ≠ V := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hV
      have hl := mem_range.mp hi
      intro heq
      have := ouInj 181 i (by decide) (by omega) heq
      omega
    let F : Finset Row := {ouRow 181,V}
    have hF : F ∈ (insert (ouRow 181) original).powersetCard 2 := by
      exact mem_powersetCard.mpr
        ⟨insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.mpr (mem_insert_of_mem hV)),card_pair hne⟩
    intro d _ hz
    apply owDouble (ouDot_full OwTarget.span) ouInj 181 (le_refl _) (by decide) F hF d
    intro U hu
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    simp only [F,mem_insert,mem_singleton,not_or] at hb
    exact hz U (mem_erase.mpr ⟨hb.2,(mem_insert.mp ha).resolve_left hb.1⟩)
  by_cases hc : C ∈ original
  · exact h C hc
  obtain ⟨V,hV⟩ := original_nonempty
  rw [erase_eq_of_notMem hc]
  exact fun d hd h₀ => h V hV d hd fun U hu => h₀ U (mem_erase.mp hu).2

/-- On the original 181 rows even one additional real linear reading
cannot identify all strictly positive signals of the same total mass. -/
theorem original_collision (a : Vec) :
    ∃ w v : Vec, (∀ x ∈ OwTarget.D, 0 < w x) ∧ (∀ x ∈ OwTarget.D, 0 < v x) ∧
      ¬ (∀ x ∈ OwTarget.D, w x = v x) ∧
      (∀ C ∈ original, lin OwTarget.D C w ^ 2 = lin OwTarget.D C v ^ 2) ∧
      (∑ x ∈ OwTarget.D, w x) = (∑ x ∈ OwTarget.D, v x) ∧
      weighted OwTarget.D a w = weighted OwTarget.D a v :=
  owCollision a

/-- If two rows are appended, erase one of them. The surviving
weighted measurement is covered by the OW01 collision. -/
theorem joint_lower {ι : Type*} (J : Finset ι) (A : ι → Vec)
    (h : augmentedRecovers OwTarget.D original J A) : 3 ≤ J.card := by
  classical
  have h₂ := two_rows_necessary (D:=OwTarget.D)
    (by rw [OwTarget.D,card_range]; decide) original_nonempty h
  by_contra! hlt
  obtain ⟨k,l,hne,rfl⟩ := card_eq_two.mp (show J.card = 2 by omega)
  obtain ⟨w,v,h1,h2,hd,he,_,hl⟩ := original_collision (A l)
  have hk : Sum.inr k ∈ original.disjSum ({k,l} : Finset ι) :=
    mem_disjSum.mpr (.inr ⟨k,mem_insert_self _ _,rfl⟩)
  apply hd
  apply h _ hk w v (fun x hx => (h1 x hx).le) (fun x hx => (h2 x hx).le)
  · exact fun U hu _ => he U hu
  · intro i hi hne'
    rcases mem_insert.mp hi with rfl|hi
    · exact (hne' rfl).elim
    rw [mem_singleton.mp hi,hl]

end Example171
end
end OW04Local
