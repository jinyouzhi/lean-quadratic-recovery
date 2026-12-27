import Mathlib

/-! Two certificate rules for the finite check. A mod-p determinant
certifies a real minor, and a nonnegative combination on the support
of a balanced signal can be nonzero only off that support. -/
namespace OW04Local
open Finset
noncomputable section

variable {α β : Type*}

/-- A vanishing weighted sum of a coordinatewise nonnegative function
forces the function to vanish wherever the mass is positive. -/
theorem on_support {D : Finset α} {m f : α → ℝ}
    (hm : ∀ i ∈ D, 0 ≤ m i)
    (hf : ∀ i ∈ D, 0 < m i → 0 ≤ f i)
    (h : ∑ i ∈ D, f i * m i = 0) :
    ∀ i ∈ D, 0 < m i → f i = 0 := by
  have hz : ∀ i ∈ D, 0 ≤ f i * m i := by
    intro i hi
    rcases (hm i hi).eq_or_lt with he|hp
    · rw [← he, mul_zero]
    · exact mul_nonneg (hf i hi hp) hp.le
  intro i hi hp
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hz).mp h i hi)).resolve_right hp.ne'

/-- A dual certificate. No rank or nonnegativity hypothesis on the
coefficients is needed. This applies to signed sums of two or four rows. -/
theorem force_zero {D : Finset α} {B : Finset β} {m : α → ℝ}
    (A : β → α → ℝ) (c : β → ℝ)
    (hm : ∀ i ∈ D, 0 ≤ m i)
    (bal : ∀ j ∈ B, ∑ i ∈ D, A j i * m i = 0)
    (dom : ∀ i ∈ D, 0 < m i → 0 ≤ ∑ j ∈ B, c j * A j i) :
    ∀ i ∈ D, (∑ j ∈ B, c j * A j i) ≠ 0 → m i = 0 := by
  have ht : ∑ i ∈ D, (∑ j ∈ B, c j * A j i) * m i = 0 := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← mul_sum,bal j hj,mul_zero]
  intro i hi hn
  exact le_antisymm (le_of_not_gt fun hp => hn (on_support hm dom ht i hi hp)) (hm i hi)

/-- A nonsingular square submatrix modulo an integer lifts to an
injective real linear map. No converse is used. -/
theorem minor_injective [Fintype α] [DecidableEq α] (p : ℕ) (A : Matrix α α ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Function.Injective (A.map (Int.castRingHom ℝ)).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  change ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0 at h
  change ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det] at h ⊢
  have hn : A.det ≠ 0 := fun he => h (by rw [he,map_zero])
  change (A.det : ℝ) ≠ 0
  exact_mod_cast hn

end
end OW04Local
