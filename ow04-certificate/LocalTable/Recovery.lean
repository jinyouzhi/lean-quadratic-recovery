import LocalTable.Pairs
import Conjectures.TriangleLogSaving.Ow04.ChainGale
import Conjectures.TriangleLogSaving.Ow04.ChainValid
import Conjectures.TriangleLogSaving.Ow04.ChainChecked
import Conjectures.TriangleLogSaving.Ow04.Large
import Conjectures.TriangleLogSaving.Ow01.Left0
import Conjectures.TriangleLogSaving.Ow01.Left44
import Conjectures.TriangleLogSaving.Ow01.Left88
import Conjectures.TriangleLogSaving.Ow01.Left132
import Conjectures.TriangleLogSaving.Ow01.Triangles
import Conjectures.TriangleLogSaving.Ow01.Incidence
import Reduction

/-! Recovery of the explicit 184-row table.

We use the OW01 packed inverse by the-little-bee (5d8301ba4a4d7915fdf4b8aa6e62909dd8a8020b)
and the chain and large-support certificates of bfvx's OW04 (b6470e5d2a48ad26c6fb8ae3699cba766249e54e).
The local code compares the two row presentations, uses a separate checked
two-point argument adapted from OJ04, and proves full rank from the
first 171 rows. No import of the OW04 entry theorem or its OWFinal module.
See PROVENANCE.md for upstream credits, Apache-2.0. -/

namespace OwTarget
open Finset
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem packed_match : ∀ i ∈ I, code i = ouRM i := by decide +kernel

theorem row_match (i : ℕ) (hi : i ∈ I) : row i = ouRow i := by
  unfold row
  rw [packed_match i hi]
  rfl

theorem table_match : I.image row = (range 184).image ouRow :=
  image_congr row_match

theorem span (x : ℕ) (hx : x < 171) : ouSpan x := by
  by_cases h : x < 44
  · exact ouInv_sound ouIV0 x (by omega) h
  by_cases h' : x < 88
  · exact ouInv_sound ouIV44 x (by omega) h'
  by_cases h'' : x < 132
  · exact ouInv_sound ouIV88 x (by omega) h''
  exact ouInv_sound ouIV132 x (by omega) hx

theorem rank_from_prefix {d : ℕ → ℝ} (h : ∀ i ∈ I, lin d i = 0) :
    ∀ x ∈ D, d x = 0 := by
  apply ouDot_full span d
  intro i hi
  have hi' : i ∈ I := mem_range.mpr (by omega)
  rw [← row_match i hi']
  exact h i hi'

/-- The local and public bitmask tables agree definitionally. -/
theorem row_agrees : row = OWFixed.row := rfl

theorem local_robust : Robust := by
  apply robust_of_scene
  intro e he m d h
  have scene : OWFixed.Scene e m d := ⟨h.hm,h.supp,h.hide⟩
  by_cases meet : ∀ i ∈ active e d, ∀ j ∈ active e d, ¬ Disjoint (row i) (row j)
  · obtain ⟨k,hk,sub⟩ := OWFixed.Meet.cover_index (active e d)
      (fun _ hi => active_label hi) meet
    obtain ⟨valid,inc⟩ := OWFixed.Meet.valid_frame k hk
    apply rank_from_prefix
    exact OWFixed.Gale.projected he scene (sub.trans inc) valid (OWFixed.Meet.checked k hk)
  push Not at meet
  obtain ⟨i,hi,j,hj,hd⟩ := meet
  have hz := h.zero_total hi hj hd
  have n := h.disjoint_size hi hj hd hz (fun _ hx _ hy hne =>
    pair_impossible he h hx hy hne)
  exact (OWFixed.large_impossible he scene hi hj hd hz n).elim

theorem row_inj {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (he : row i = row j) : i = j :=
  ouInj i j (mem_range.mp hi) (mem_range.mp hj)
    ((row_match i hi).symm.trans (he.trans (row_match j hj)))

def table := I.image row

theorem table_nonempty : table.Nonempty := ⟨row 0,mem_image_of_mem _ (mem_range.mpr (by decide))⟩

theorem table_recovers : OW04Local.recovers D table := by
  intro C hc w v hw hv same
  obtain ⟨e, he, rfl⟩ := mem_image.mp hc
  apply local_robust e he w v hw hv
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  exact same (row i) (mem_erase.mpr
    ⟨fun h => hne (row_inj hi he h),mem_image_of_mem _ hi⟩)

end OwTarget
