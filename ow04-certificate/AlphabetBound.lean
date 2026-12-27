import Weighted

/-! A counting bound for any finite family of additional rows. The
alphabet may be chosen separately for every row, and coefficients with
opposite signs count as a single symbol. -/

namespace OW04Local
open Finset
noncomputable section

variable {ι : Type*} {D : Row} {M : Finset Row} {q : ℕ}
variable {J : Finset ι} {A : ι → Vec}

/-- Each row uses at most q different squared coefficients on D. -/
def boundedSquares (D : Row) (q : ℕ) (A : ι → Vec) : Prop :=
  ∀ k, ∃ S : Finset ℝ, S.card ≤ q ∧ ∀ i ∈ D, A k i ^ 2 ∈ S

private lemma encode_row (ha : boundedSquares D q A) (k : ι) :
    ∃ f : D → Fin q, ∀ i j : D, f i = f j → A k i ^ 2 = A k j ^ 2 := by
  obtain ⟨S,hsize,hS⟩ := ha k
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin q) by simpa using hsize)
  refine ⟨fun i => g ⟨A k i ^ 2,hS i i.property⟩,fun i j hij => ?_⟩
  exact congrArg Subtype.val (g.injective hij)

/-- Puncturing any one added index leaves a distinct word at every
coordinate. No recovery property of the original table is needed. -/
theorem alphabet_bound (hD : 2 ≤ D.card) (hM : M.Nonempty)
    (ha : boundedSquares D q A) (h : augmentedRecovers D M J A) :
    D.card ≤ q ^ (J.card-1) := by
  classical
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2)
    (two_rows_necessary hD hM h))
  choose f hf using encode_row ha
  let word : D → (J.erase t → Fin q) := fun i k => f k i
  have inj : Function.Injective word := by
    intro i j hw
    apply Subtype.ext
    by_contra hne
    obtain ⟨k,hk,l,hl,hkl,hki,hli⟩ := needs_separation hM h i i.property j j.property hne
    have eq (r : ι) (hr : r ∈ J) (hr' : r ≠ t) : A r i ^ 2 = A r j ^ 2 :=
      hf r i j (congrFun hw ⟨r,mem_erase.mpr ⟨hr',hr⟩⟩)
    by_cases he : k = t
    · exact hli (eq l hl (fun hlt => hkl (he.trans hlt.symm)))
    exact hki (eq k hk he)
  have hc := Fintype.card_le_of_injective word inj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, card_erase_of_mem ht] using hc

end
end OW04Local
