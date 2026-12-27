import TriangleMoments.High.SparsePolynomial
import TriangleMoments.High.Separation

/-! Select the observed powers separately at each lag. A rule can be
compressed before any signal or any grid step has been chosen. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial Moments FixedGrid CutKernel

variable {N k r : ℕ}

/-- Evaluate a filter only at its lag's midpoint nodes. -/
def nodes (N k : ℕ) (i : ↥(Moments.diag N k)) := midpoint N k i.val

def thin (N : ℕ) (P : Filters) : Filters :=
  fun k => (Sparse.compress (nodes N k) (P k)).choose

theorem thin_spec (N : ℕ) (P : Filters) (k : ℕ) :
    (thin N P k).support ⊆ (P k).support ∧
    (thin N P k).support.card ≤ N-k ∧ mass (thin N P k) ≤ mass (P k) ∧
    ∀ i ∈ Moments.diag N k, (thin N P k).eval (midpoint N k i) =
      (P k).eval (midpoint N k i) := by
  obtain ⟨hs,hc,hm,he⟩ := (Sparse.compress (nodes N k) (P k)).choose_spec
  have hd : Fintype.card ↥(Moments.diag N k) = N-k := by
    rw [Fintype.card_coe,Moments.diag,Nat.card_Icc,Nat.add_sub_cancel]
  exact ⟨hs,hc.trans_eq hd,hm,fun i hi => he ⟨i,hi⟩⟩

theorem thin_data (N : ℕ) (P : Filters) (a : Signal) :
    (∑ k ∈ range N, readLag N k (thin N P k) (data N a)) =
      ∑ k ∈ range N, readLag N k (P k) (data N a) := by
  refine sum_congr rfl fun k hk => ?_
  rw [read_at_nodes (mem_range.mp hk),read_at_nodes (mem_range.mp hk)]
  exact sum_congr rfl fun i hi => congrArg (· * (a i * a (i+k))) ((thin_spec N P k).2.2.2 i hi)

theorem thin_error (N : ℕ) {q : ℝ} (hq : 0 < q) (P : Filters) (a : Signal) :
    |linearRule N q (thin N P) (record N q a) -
      ∑ k ∈ range N, readLag N k (P k) (data N a)| ≤
        (N:ℝ)*q/2 * ∑ k ∈ range N, mass (P k) := by
  rw [← thin_data]
  exact (linear_record_error hq (thin N P) a).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (thin_spec N P k).2.2.1) (by positivity))

/-- Keep the same number of slots on every lag. Unused slots can be filled
with original orders. The two differences count inserted and removed slots. -/
def replacement (N r : ℕ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ k < N, (S k).card = N-k ∧
    (S k \ range (N-k)).card = (range (N-k) \ S k).card ∧
    (S k \ range (N-k)).card ≤ (if k < r then r else 0) ∧
    ∀ s ∈ S k, s+k < N ∨ (s,k) ∈ extras N r

theorem thin_slots (N r : ℕ) :
    ∃ S, replacement N r S ∧ ∀ q (c d : Codes), (∀ k < N, ∀ s ∈ S k, c s k = d s k) →
      linearRule N q (thin N (padFilters N r)) c = linearRule N q (thin N (padFilters N r)) d := by
  let P := padFilters N r
  let Q := thin N P
  have hs (k : ℕ) : ∃ A, (Q k).support ⊆ A ∧ A ⊆ (P k).support ∪ range (N-k) ∧
      A.card = N-k :=
    exists_subsuperset_card_eq ((thin_spec N P k).1.trans subset_union_left)
      (thin_spec N P k).2.1 ((card_range (N-k)).symm.le.trans (card_le_card subset_union_right))
  choose S hS using hs
  refine ⟨S,fun k hk => ?_,fun q c d h => ?_⟩
  · let m := if k < r then r else 0
    have he (s : ℕ) (hu : s ∈ S k \ range (N-k)) : s ∈ Ico (N-k) (N-k+m) := by
      obtain ⟨hs₁,hs₂⟩ := mem_sdiff.mp hu
      have hp := (mem_union.mp ((hS k).2.1 hs₁)).resolve_right hs₂
      have hd := le_natDegree_of_ne_zero (mem_support_iff.mp hp)
      have hl := hd.trans (padGrid_order N k r _)
      unfold order at hl
      rw [mem_Ico]
      rw [mem_range] at hs₂
      unfold m
      omega
    refine ⟨(hS k).2.2,card_sdiff_comm ((hS k).2.2.trans (card_range _).symm),?_,?_⟩
    · have hb := card_le_card (show S k \ range (N-k) ⊆ Ico (N-k) (N-k+m) from fun {_} => he _)
      rw [Nat.card_Ico] at hb
      change _ ≤ m
      omega
    · intro s hu
      by_cases h : s+k < N
      · exact Or.inl h
      have hl := mem_Ico.mp (he s (mem_sdiff.mpr ⟨hu,by rw [mem_range]; omega⟩))
      have hkr : k < r := by unfold m at hl; split at hl <;> omega
      unfold m at hl
      rw [ite_eq_left hkr] at hl
      exact Or.inr (mem_image.mpr ⟨(k,s-(N-k)),
        mem_product.mpr ⟨mem_range.mpr hkr,mem_range.mpr (by omega)⟩,
        Prod.ext (by dsimp; omega) rfl⟩)
  · rw [linearRule,linearRule]
    congr 1
    refine sum_congr rfl fun k hk => sum_congr rfl fun s hu => ?_
    dsimp only
    rw [h k (mem_range.mp hk) s ((hS k).1 hu)]

end TriangleMoments.LagInterpolation
end
