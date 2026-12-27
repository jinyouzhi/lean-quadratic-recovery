import AlphabetCode

/-! The exact alphabet threshold, with an explicit binary augmentation for
the 171-coordinate problem. The recovery assumption on the base table
remains a hypothesis of the construction. -/

namespace OW04Local
open Finset
noncomputable section

variable {ι : Type*} {D : Row} {M : Finset Row} {n m q : ℕ}

/-- Extend any injection from the coordinates into the available labels
to a total labelling, using label zero outside the measured domain. -/
theorem label_exists (hq : 2 ≤ q) (hc : D.card ≤ q^n) :
    ∃ label : ℕ → Fin (q^n), Set.InjOn label ↑D := by
  have hp : 0 < q := by omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (Fin (q^n)) by simpa using hc)
  let label (i : ℕ) := if hi : i ∈ D then g ⟨i,hi⟩ else ⟨0,by positivity⟩
  refine ⟨label,?_⟩
  intro i hi j hj heq
  have hi' : i ∈ D := hi
  have hj' : j ∈ D := hj
  simp only [label,dite_eq_left hi',dite_eq_left hj'] at heq
  exact congrArg Subtype.val (g.injective heq)

/-- The exact threshold for any q ≥ 2. The upper construction even uses
one common alphabet of nonnegative integers on all rows. -/
theorem alphabet_iff (hq : 2 ≤ q) (hD : 3 ≤ D.card) (hM : M.Nonempty)
    (h : recovers D M) :
    (∃ A : Fin m → Vec, boundedSquares D q A ∧ augmentedRecovers D M univ A) ↔
      D.card ≤ q^(m-1) := by
  constructor
  · rintro ⟨A,ha,hr⟩
    simpa using alphabet_bound (by omega : 2 ≤ D.card) hM ha hr
  intro hc
  cases m with
  | zero => simp at hc; omega
  | succ n =>
    have : NeZero q := ⟨by omega⟩
    obtain ⟨label,hinj⟩ := label_exists (n:=n) hq hc
    exact ⟨checkRows label,checkRows_bounded label,checkRows_recover hD hM h label hinj⟩

/-- A binary row is an ordinary subset sum before squaring. -/
def binaryRows (A : ι → Vec) : Prop :=
  ∀ k i, A k i = 0 ∨ A k i = 1

theorem binary_bounded {A : ι → Vec} (ha : binaryRows A) : boundedSquares D 2 A := by
  intro k
  refine ⟨{0,1},by simp,fun i _ => ?_⟩
  rcases ha k i with hx|hx <;> simp [hx]

theorem binary_checkRows (label : ℕ → Fin (2^n)) : binaryRows (checkRows label) := by
  intro k i
  let v : Fin 2 := checkWord (label i) k
  change (v.val:ℝ) = 0 ∨ (v.val:ℝ) = 1
  rcases (by omega : v.val = 0 ∨ v.val = 1) with he|he <;> simp [he]

theorem binary_iff (hD : 3 ≤ D.card) (hM : M.Nonempty) (h : recovers D M) :
    (∃ A : Fin m → Vec, binaryRows A ∧ augmentedRecovers D M univ A) ↔
      D.card ≤ 2^(m-1) := by
  constructor
  · rintro ⟨A,ha,hr⟩
    exact (alphabet_iff (q:=2) le_rfl hD hM h).mp ⟨A,binary_bounded ha,hr⟩
  intro hc
  cases m with
  | zero => simp at hc; omega
  | succ n =>
    obtain ⟨label,hinj⟩ := label_exists (n:=n) (q:=2) le_rfl hc
    exact ⟨checkRows label,binary_checkRows label,checkRows_recover hD hM h label hinj⟩

/-- Labels for the points 0 through 170 are their own indices. -/
def label171 (i : ℕ) : Fin (2^8) := ⟨i % 256, Nat.mod_lt _ (by decide : 0 < 256)⟩

/-- Row zero is the parity check. Rows one through eight are the bits
of the coordinate index, starting with the least significant bit. -/
def binary171Rows : Fin 9 → Vec := checkRows (n:=8) (q:=2) label171

theorem binary171_rows : binaryRows binary171Rows := binary_checkRows label171

private lemma digit171 {i : ℕ} (hi : i < 171) (k : Fin 8) :
    (((finFunctionFinEquiv (m:=2) (n:=8)).symm (label171 i)) k).val =
      i / 2^k.val % 2 := by
  change i % 256 / 2^k.val % 2 = _
  rw [Nat.mod_eq_of_lt (by omega : i < 256)]

/-- The eight ordinary data rows, as bit-extraction formulas. -/
theorem binary171_digit {i : ℕ} (hi : i < 171) (k : Fin 8) :
    binary171Rows k.succ i = ((i / 2^k.val % 2 : ℕ) : ℝ) := by
  simp only [binary171Rows,checkRows,checkWord,Fin.cons_succ,digit171 hi]

private lemma parity_val (s : Finset (Fin 8)) (f : Fin 8 → Fin 2) :
    (∑ k ∈ s, f k).val = (∑ k ∈ s, (f k).val) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk,Fin.val_add,ih,Nat.add_mod_mod]

/-- The remaining row records the parity of the eight data bits. -/
theorem binary171_parity {i : ℕ} (hi : i < 171) :
    binary171Rows 0 i = (((∑ k : Fin 8, i / 2^k.val % 2) % 2 : ℕ) : ℝ) := by
  have neg (u : Fin 2) : -u = u := by fin_cases u <;> decide
  simp only [binary171Rows,checkRows,checkWord,Fin.cons_zero,neg,parity_val,digit171 hi]

theorem binary171_recover (hM : M.Nonempty) (h : recovers (range 171) M) :
    augmentedRecovers (range 171) M univ binary171Rows := by
  apply checkRows_recover (by simp) hM h
  intro i hi j hj he
  have hi' : i < 171 := mem_range.mp hi
  have hj' : j < 171 := mem_range.mp hj
  have he' : i % 256 = j % 256 := congrArg Fin.val he
  rwa [Nat.mod_eq_of_lt (by omega : i < 256),Nat.mod_eq_of_lt (by omega : j < 256)] at he'

/-- Nine extra binary measurements suffice and fewer cannot suffice. -/
theorem binary171_iff (hM : M.Nonempty) (h : recovers (range 171) M) :
    (∃ A : Fin m → Vec, binaryRows A ∧ augmentedRecovers (range 171) M univ A) ↔
      9 ≤ m := by
  rw [binary_iff (by simp) hM h,card_range]
  constructor
  · intro hsize
    by_contra! hsmall
    have he : (2:ℕ)^(m-1) ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro hlarge
  exact le_trans (by decide : 171 ≤ (2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega))

end
end OW04Local
