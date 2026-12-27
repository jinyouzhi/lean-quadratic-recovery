import Joint

/-! Exact transport for inputs with rational coordinates. In the
quadratic-field representation a reading is a pair of coefficients.
This calculation does not assume access to components of an arbitrary
real reading. The recovery theorem in Joint.lean has no such encoding
hypothesis and applies to all nonnegative real signals. -/
namespace OW04Local
open Finset
noncomputable section

def rampSum (D : Row) (w : Vec) := ∑ i ∈ D, ((i:ℝ)+1)*w i

theorem signed_le_ramp {D : Row} (U : Row) {w : Vec} (hw : ∀ i ∈ D, 0 ≤ w i) :
    |lin D U w| ≤ rampSum D w := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have ha : 1 ≤ (i:ℝ)+1 := by simp
  split <;> simp only [abs_neg,abs_of_nonneg (hw i hi)] <;>
    exact le_mul_of_one_le_left (hw i hi) ha

theorem split_square (D U : Row) (w : Vec) :
    weighted D (liftRow (Real.sqrt 5) U) w ^ 2 =
      (lin D U w ^ 2 + 5 * rampSum D w ^ 2) +
      (2 * lin D U w * rampSum D w) * Real.sqrt 5 := by
  rw [liftRow_linear]
  change (lin D U w + Real.sqrt 5 * rampSum D w)^2 = _
  rw [add_sq,mul_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem split_invert {s x : ℝ} (hs : |s| ≤ x) :
    let a := s^2 + 5*x^2
    let b := 2*s*x
    let r := Real.sqrt (a^2-5*b^2)
    (a-r)/2 = s^2 ∧ (a+r)/10 = x^2 := by
  intro a b r
  have hx : 0 ≤ x := le_trans (abs_nonneg s) hs
  have hu : s^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have he : r = 5*x^2-s^2 := by
    unfold r a b
    rw [show (s^2+5*x^2)^2-5*(2*s*x)^2 = (5*x^2-s^2)^2 by ring]
    exact Real.sqrt_sq (by nlinarith only [hu,sq_nonneg x])
  rw [he]
  unfold a
  constructor <;> ring

/-- One retained supplementary label suffices to extract its underlying
signed square and the extra nonnegative ramp sum. -/
theorem decode_joint_label {D : Row} (U : Row) {w : Vec} (hw : ∀ i ∈ D, 0 ≤ w i) :
    let a := lin D U w ^ 2 + 5 * rampSum D w ^ 2
    let b := 2 * lin D U w * rampSum D w
    let r := Real.sqrt (a^2-5*b^2)
    (a-r)/2 = lin D U w ^ 2 ∧ Real.sqrt ((a+r)/10) = rampSum D w := by
  have h := signed_le_ramp U hw
  obtain ⟨ha,hb⟩ := split_invert h
  refine ⟨ha,?_⟩
  rw [hb,Real.sqrt_sq ((abs_nonneg _).trans h)]

/-- The two rational components of a number in Q(√5) are unique. -/
theorem split_unique (a b c d : ℚ)
    (h : (a:ℝ) + b * Real.sqrt 5 = (c:ℝ) + d * Real.sqrt 5) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hn
    have hi : Irrational (Real.sqrt 5) := by
      simpa using (by decide : Nat.Prime 5).irrational_sqrt
    apply hi
    refine ⟨(c-a)/(b-d),?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast (sub_ne_zero.mpr hn) : (b:ℝ)-d ≠ 0)]
    linarith
  rw [hbd] at h
  exact ⟨by exact_mod_cast add_right_cancel h,hbd⟩

end
end OW04Local
