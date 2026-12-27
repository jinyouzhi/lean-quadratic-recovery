import Frozen
import Alphabet
import AugmentStability
import Certificate
import SignPatterns
import Boundary
import JointReadings

/-! Specializations to the actual 171-point, 184-row table of OW04.
The result on the original support class is OW04Local.frozen. This module
classifies the residual ambiguity and gives additive repairs for the larger
class of all nonnegative signals. In these repairs the extra readings also
participate in the erasure, with separate labels. -/

namespace OW04Local.Example171
open Finset OwTarget
noncomputable section

theorem dimensions : D.card = 171 ∧ table.card = 184 := by
  refine ⟨card_range _,?_⟩
  rw [table,card_image_of_injOn (fun _ hi _ hj hij => row_inj hi hj hij)]
  exact card_range _

private lemma enough : 3 ≤ D.card := by rw [dimensions.1]; decide

/-- On the original rows, all ambiguities on the closed orthant are swaps. -/
theorem all_collisions {C : Row} (hc : C ∈ table) {w v : Vec}
    (hw : ∀ i ∈ D, 0 ≤ w i) (hv : ∀ i ∈ D, 0 ≤ v i) :
    (∀ U ∈ table.erase C, OW04Local.lin D U w ^ 2 = OW04Local.lin D U v ^ 2) ↔
      (∀ i ∈ D, w i = v i) ∨ twoSwap D w v :=
  nonnegative_collision_iff enough table_recovers hc hw hv

theorem all_erasure_tests : test D table := recovery_iff.mp table_recovers

/-- A single extra measurement cannot suffice. The two ramps do suffice. -/
theorem real_optimum :
    (∀ a : Vec, ¬ augmentedRecovers D table ({0} : Finset ℕ) (fun _ => a)) ∧
    augmentedRecovers D table univ ramps :=
  ⟨fun a => one_row_impossible (by rw [dimensions.1]; decide) table_nonempty 0 (fun _ => a),
    two_ramps enough table_nonempty table_recovers⟩

theorem finite_alphabet {m q : ℕ} (hq : 2 ≤ q) :
    (∃ A : Fin m → Vec, boundedSquares D q A ∧ augmentedRecovers D table univ A) ↔
      171 ≤ q^(m-1) := by
  rw [alphabet_iff hq enough table_nonempty table_recovers, dimensions.1]

theorem binary_optimum (m : ℕ) :
    (∃ A : Fin m → Vec, binaryRows A ∧ augmentedRecovers D table univ A) ↔ 9 ≤ m :=
  binary171_iff table_nonempty table_recovers

theorem explicit_binary :
    binaryRows binary171Rows ∧ augmentedRecovers D table univ binary171Rows :=
  ⟨binary171_rows, binary171_recover table_nonempty table_recovers⟩

theorem real_stability :
    stableAfterErase D (table.disjSum univ) (Sum.elim rowSigns ramps) :=
  augmented_stability real_optimum.2

theorem binary_stability :
    stableAfterErase D (table.disjSum univ) (Sum.elim rowSigns binary171Rows) :=
  augmented_stability explicit_binary.2

/-- This statement does not use extra weighted rows. Three coordinates must
stand clear of the error floor in the combined signal. -/
theorem original_stability :
    ∃ K : ℝ, 0 < K ∧ ∀ C ∈ table, ∀ ε : ℝ, 0 ≤ ε → ∀ w v : Vec,
      (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
      (∀ U ∈ table.erase C,
        |OW04Local.lin D U w ^ 2 - OW04Local.lin D U v ^ 2| ≤ ε^2) →
      3 ≤ (D.filter fun i => 2*(K*ε) < w i+v i).card →
      ∀ i ∈ D, |w i-v i| ≤ K*ε :=
  margin_stability enough table_recovers

end
end OW04Local.Example171
