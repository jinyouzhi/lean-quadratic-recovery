import Mathlib

/-! A necessary and sufficient condition for one-row-erasure recovery from squared signed sums.
This file proves the model reduction, independent of the numerical certificate.
It does not assume or assert that the specific OW04 matrix passes the check. -/
namespace OW04Local
open Finset
noncomputable section

abbrev Row := Finset ℕ
abbrev Vec := ℕ → ℝ

def lin (D C : Row) (u : Vec) : ℝ :=
  ∑ i ∈ D, if i ∈ C then -u i else u i

def good (D : Row) (w : Vec) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun i => 0 < w i).card

def recovers (D : Row) (M : Finset Row) : Prop :=
  ∀ C ∈ M, ∀ w v : Vec, good D w → good D v →
    (∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2) → ∀ i ∈ D, w i = v i

/-- A weaker test at first sight. Both inputs must have the same support. -/
def sameSupportRecovery (D : Row) (M : Finset Row) : Prop :=
  ∀ C ∈ M, ∀ w v : Vec, good D w → good D v →
    (∀ i ∈ D, (0 < w i ↔ 0 < v i)) →
    (∀ U ∈ M.erase C, lin D U w ^ 2 = lin D U v ^ 2) → ∀ i ∈ D, w i = v i

/-- On T there is a positive mass balancing all rows in F. -/
def balances (D T : Row) (F : Finset Row) : Prop :=
  ∃ m : Vec, (∀ i ∈ D, 0 ≤ m i) ∧ (∀ i ∈ D, (i ∈ T ↔ 0 < m i)) ∧
     ∀ U ∈ F, lin D U m = 0

/-- Full column rank after restricting the matrix to T. -/
def fullOn (D T : Row) (M : Finset Row) : Prop :=
  ∀ d : Vec, (∀ i ∈ D, i ∉ T → d i = 0) →
    (∀ U ∈ M, lin D U d = 0) → ∀ i ∈ D, d i = 0

/-- The surviving rows partition into balanced rows and rows that see the
difference as zero. The support T must include at least three coordinates. -/
def test (D : Row) (M : Finset Row) : Prop :=
  ∀ C ∈ M, ∀ F ⊆ M.erase C, ∀ T ⊆ D, 3 ≤ T.card →
    balances D T F → fullOn D T (M.erase C \ F)

lemma lin_add (D C : Row) (w v : Vec) :
    lin D C (w + v) = lin D C w + lin D C v := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  split <;> ring

lemma lin_sub (D C : Row) (w v : Vec) :
    lin D C (w - v) = lin D C w - lin D C v := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  split <;> ring

theorem recovers_of_test {D : Row} {M : Finset Row} (h : test D M) :
    recovers D M := by
  classical
  intro C hC w v hw hv heq
  let F := (M.erase C).filter fun U => lin D U w ≠ lin D U v
  let T := D.filter fun i => 0 < (w + v) i
  have hpos : ∀ i ∈ D, 0 ≤ (w + v) i :=
    fun i hi => add_nonneg (hw.1 i hi) (hv.1 i hi)
  have hT : ∀ i ∈ D, (i ∈ T ↔ 0 < (w + v) i) :=
    fun i hi => by simp [T,hi]
  have hcard : 3 ≤ T.card := by
    refine hw.2.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    exact (hT i hi).mpr (add_pos_of_pos_of_nonneg hp (hv.1 i hi))
  have hb : balances D T F := by
    refine ⟨w + v,hpos,hT,?_⟩
    intro U hU
    obtain ⟨hu,hne⟩ := mem_filter.mp hU
    rw [lin_add]
    exact (mul_eq_zero.mp (show (lin D U w - lin D U v) * (lin D U w + lin D U v) = 0
      by nlinarith [heq U hu])).resolve_left (sub_ne_zero.mpr hne)
  have hz : ∀ i ∈ D, (w - v) i = 0 := by
    apply h C hC F (filter_subset _ _) T (filter_subset _ _) hcard hb
    · intro i hi hi'
      have hp := le_of_not_gt (mt (hT i hi).mpr hi')
      simp only [Pi.add_apply] at hp
      simp only [Pi.sub_apply]
      linarith [hw.1 i hi,hv.1 i hi]
    · intro U hU
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hU
      rw [lin_sub,sub_eq_zero]
      by_contra hne
      exact hn (mem_filter.mpr ⟨hu,hne⟩)
  exact fun i hi => sub_eq_zero.mp (hz i hi)
lemma lin_smul (D C : Row) (t : ℝ) (d : Vec) :
    lin D C (t • d) = t * lin D C d := by
  unfold lin
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  split <;> ring

/-- A failed rank test produces two signals having the same positive
support. Thus allowing different supports does not change injectivity. -/
theorem test_of_same {D : Row} {M : Finset Row} (h : sameSupportRecovery D M) :
    test D M := by
  classical
  intro C hC F hF T hT hc hb d hd hz
  obtain ⟨m,hm,hmt,hb⟩ := hb
  have hn : T.Nonempty := card_pos.mp (by omega)
  let radius := fun i => m i / (1+|d i|)
  obtain ⟨j,hj,hmin⟩ := exists_min_image T radius hn
  let t := radius j
  have ht : 0 < t := div_pos ((hmt j (hT hj)).mp hj) (by positivity)
  have hpos (i : ℕ) (hi : i ∈ T) : |(t • d) i| < m i := by
    have h1 : t * (1+|d i|) ≤ m i :=
      (le_div_iff₀ (by positivity : 0 < 1+|d i|)).mp (hmin i hi)
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
    linarith
  have hboth (i : ℕ) (hi : i ∈ T) :
      0 < (m + t • d) i ∧ 0 < (m - t • d) i := by
    obtain ⟨h1,h2⟩ := abs_lt.mp (hpos i hi)
    simp only [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith
  have hg : good D (m + t • d) ∧ good D (m - t • d) := by
    have aux (w : Vec) (hw : ∀ i ∈ T, 0 < w i) (ho : ∀ i ∈ D, i ∉ T → w i = m i) :
        good D w := by
      constructor
      · intro i hi
        by_cases hmem : i ∈ T
        · exact (hw i hmem).le
        · exact (ho i hi hmem).symm ▸ hm i hi
      · exact hc.trans (card_le_card (fun i hi => mem_filter.mpr ⟨hT hi,hw i hi⟩))
    exact ⟨aux _ (fun i hi => (hboth i hi).1) (fun i hi ho => by simp [hd i hi ho]),
      aux _ (fun i hi => (hboth i hi).2) (fun i hi ho => by simp [hd i hi ho])⟩
  have heq : ∀ U ∈ M.erase C,
      lin D U (m + t • d)^2 = lin D U (m - t • d)^2 := by
    intro U hU
    rw [lin_add,lin_sub,lin_smul]
    by_cases hmem : U ∈ F
    · rw [hb U hmem]
      ring
    · rw [hz U (mem_sdiff.mpr ⟨hU,hmem⟩)]
      ring
  intro i hi
  have hsame : ∀ k ∈ D, 0 < (m + t • d) k ↔ 0 < (m - t • d) k := by
    intro k hk
    by_cases hp : k ∈ T
    · exact iff_of_true (hboth k hp).1 (hboth k hp).2
    · simp [hd k hk hp]
  have hh := h C hC _ _ hg.1 hg.2 hsame heq i hi
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show t * d i = 0 by linarith)).resolve_left ht.ne'

theorem same_of_recovers {D : Row} {M : Finset Row} (h : recovers D M) :
    sameSupportRecovery D M :=
  fun C hC w v hw hv _ heq => h C hC w v hw hv heq

theorem same_iff {D : Row} {M : Finset Row} : recovers D M ↔ sameSupportRecovery D M :=
  ⟨same_of_recovers,fun h => recovers_of_test (test_of_same h)⟩

theorem recovery_iff {D : Row} {M : Finset Row} : recovers D M ↔ test D M :=
  ⟨fun h => test_of_same (same_of_recovers h),recovers_of_test⟩

end
end OW04Local
