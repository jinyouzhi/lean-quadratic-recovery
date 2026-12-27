import IntegerShift
import JointBase
import AugmentStability

/-! Three positive measurements in place of OW04's three repairs.
The complete table has 184 rows, one arbitrary erasure is allowed, and
there is now no restriction on the support of the nonnegative input. -/
namespace OW04Local
open Finset
noncomputable section

theorem keepsRanks_large (D : Row) (R J : Finset Row) {t : ℝ}
    (ht : (Nat.factorial D.card : ℝ) < t) : keepsRanks D R J t := by
  intro T hT _ S _ hf d hd hz
  exact fullOn_shift hT hf ht d hd hz

theorem keepsRanks_irrational (D : Row) (R J : Finset Row) {t : ℝ}
    (ht : Irrational t) : keepsRanks D R J t := by
  intro T hT _ S _ hf d hd hz
  exact fullOn_shift_irrational hT hf ht d hd hz

/-- Any irrational slope above two works for every admissible table. -/
theorem irrational_transfer {D : Row} {M J : Finset Row} {t : ℝ}
    (hD : 3 ≤ D.card) (hj : 2 ≤ J.card)
    (hf : ∀ C : Row, fullOn D D (M.erase C)) (h : recovers D (M ∪ J))
    (ht : 2 < t) (hirr : Irrational t) :
    augmentedRecovers D M J (liftRow t) :=
  lift_recovers hD hj hf h ht (keepsRanks_irrational _ _ _ hirr)


namespace Example171
open OwTarget

theorem repairs_size : owThree.card = 3 := by decide

theorem joint_recover {t : ℝ} (ht : 2 < t)
    (hk : keepsRanks D (original ∪ owThree) owThree t) :
    augmentedRecovers D original owThree (liftRow t) := by
  exact lift_recovers (by rw [D,card_range]; decide) (by rw [repairs_size]; decide)
    original_rank (by rw [original_union]; exact table_recovers) ht hk

/-- Integer weights usable without testing candidate determinants. -/
def integerRamp : ℝ := (Nat.factorial 171 : ℝ) + 1

theorem joint_integer :
    augmentedRecovers D original owThree (liftRow integerRamp) := by
  have ht : (Nat.factorial 171 : ℝ) < integerRamp := by
    unfold integerRamp
    linarith
  have h₂ : (2:ℝ) ≤ (Nat.factorial 171 : ℝ) := by
    exact_mod_cast (show 2 ≤ Nat.factorial 171 from Nat.factorial_le (by decide : 2 ≤ 171))
  apply joint_recover (h₂.trans_lt ht)
  apply keepsRanks_large
  rw [D,card_range]
  exact ht

/-- The optimum at the 181-row starting table is exactly three,
allowing arbitrary real weights on the added rows. -/
theorem joint_optimum :
    IsLeast {m : ℕ | ∃ (J : Finset Row) (A : Row → Vec),
      J.card = m ∧ augmentedRecovers D original J A} 3 := by
  refine ⟨⟨owThree,liftRow integerRamp,repairs_size,joint_integer⟩,?_⟩
  rintro _ ⟨J,A,rfl,h⟩
  exact joint_lower J A h

theorem joint_integer_stable :
    stableAfterErase D (original.disjSum owThree) (Sum.elim rowSigns (liftRow integerRamp)) :=
  augmented_stability joint_integer

/-- Small explicit coefficients over a fixed real quadratic field.
The old 181 signs are retained, and the three new labels are exactly
the same sets as in the OW04 witness. -/
theorem joint_sqrt_five :
    augmentedRecovers D original owThree (liftRow (Real.sqrt 5)) := by
  apply joint_recover
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · apply keepsRanks_irrational
    simpa using (by decide : Nat.Prime 5).irrational_sqrt

theorem joint_coefficients (U : Row) (i : ℕ) (hi : i ∈ D) :
    1 < liftRow (Real.sqrt 5) U i ∧ liftRow (Real.sqrt 5) U i < 384 := by
  have hu : (i:ℝ)+1 ≤ 171 := by
    exact_mod_cast (show i+1 ≤ 171 from mem_range.mp hi)
  have lo := mul_lt_mul_of_pos_right
    (show (2:ℝ) < Real.sqrt 5 from (Real.lt_sqrt (by norm_num)).mpr (by norm_num))
    (show 0 < (i:ℝ)+1 by positivity)
  have up := mul_lt_mul_of_pos_right
    (show Real.sqrt 5 < (2237:ℝ)/1000 from (Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    (show 0 < (i:ℝ)+1 by positivity)
  unfold liftRow rowSigns
  split <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem joint_stable :
    stableAfterErase D (original.disjSum owThree)
      (Sum.elim rowSigns (liftRow (Real.sqrt 5))) :=
  augmented_stability joint_sqrt_five

theorem joint_size : (original.disjSum owThree).card = 184 := by
  rw [card_disjSum,original_size,repairs_size]


end Example171
end
end OW04Local
