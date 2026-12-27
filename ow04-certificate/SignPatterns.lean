import Classification

/-! Two facts used in the exact decoder. They apply to any recovering table.
The decoder enumerates the negative rows, never assigning a sign to a zero. -/
namespace OW04Local
open Finset
noncomputable section

variable {D C U V : Row} {M : Finset Row} {w v : Vec}

/-- Strictly negative rows must meet on a positive coordinate. -/
theorem negative_meet (hw : ∀ i ∈ D, 0 ≤ w i)
    (hu : lin D U w < 0) (hv : lin D V w < 0) :
    ∃ i ∈ D, i ∈ U ∧ i ∈ V ∧ 0 < w i := by
  by_contra! h
  have hh : 0 ≤ lin D U w + lin D V w := by
    unfold lin
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro i hi
    by_cases a : i ∈ U <;> by_cases b : i ∈ V <;> simp only [a, b, ite_true, ite_false]
    · linarith [h i hi a b]
    · linarith
    · linarith
    · linarith [hw i hi]
  linarith

/-- A strict sign mask and squared data determine at most one solution. -/
theorem unique_of_negative_mask (hD : 3 ≤ D.card) (h : recovers D M) (hC : C ∈ M)
    (hs : ∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2)
    (hm : ∀ U ∈ M.erase C, lin D U w < 0 ↔ lin D U v < 0) :
    ∀ i ∈ D, w i = v i := by
  have ht : ∀ U ∈ M.erase C, lin D U (w - v) = 0 := by
    intro U hU
    rw [lin_sub, sub_eq_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs U hU) with eq|eq
    · exact eq
    rcases lt_or_ge (lin D U w) 0 with hw|hw
    · linarith [(hm U hU).mp hw]
    · have hv : 0 ≤ lin D U v := le_of_not_gt (mt (hm U hU).mpr (not_lt.mpr hw))
      linarith
  intro i hi
  exact sub_eq_zero.mp (full_after_erasure hD h hC (w-v) (fun _ hx hn => (hn hx).elim) ht i hi)

end
end OW04Local
