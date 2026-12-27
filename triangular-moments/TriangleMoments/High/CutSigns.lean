import TriangleMoments.High.LagGrid

/-! Alternating coefficient signs, preserved by multiplication. This is
coefficientwise nonnegativity after substituting the negative variable. -/
noncomputable section
namespace TriangleMoments.LagInterpolation.Step
open Polynomial Finset
variable {N k t r : ℕ}

def Alt (p : ℝ[X]) : Prop := ∀ i : ℕ, 0 ≤ (-1:ℝ)^i * p.coeff i

namespace Alt

theorem const {a : ℝ} (ha : 0 ≤ a) : Alt (C a) := by
  intro i
  rw [coeff_C]
  split
  · next h => subst i; simpa
  · rw [mul_zero]

theorem linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Alt (C a - C b * X) := by
  intro i
  rw [coeff_sub,coeff_C,coeff_C_mul_X]
  by_cases h : i = 0
  · subst i; simpa
  by_cases ht : i = 1
  · subst i; simpa
  simp [h,ht]

theorem mul {p q : ℝ[X]} (hp : Alt p) (hq : Alt q) : Alt (p*q) := by
  intro i
  rw [coeff_mul,mul_sum]
  apply sum_nonneg
  intro ab hab
  have he : ab.1 + ab.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [←he,pow_add,mul_mul_mul_comm]
  exact mul_nonneg (hp ab.1) (hq ab.2)

theorem prod (t : ℕ) (f : ℕ → ℝ[X]) (h : ∀ j, Alt (f j)) :
    Alt (∏ j ∈ range t, f j) := by
  induction t with
  | zero => simpa using (const (by norm_num : (0:ℝ) ≤ 1))
  | succ t ih =>
    rw [prod_range_succ]
    exact ih.mul (h t)

end Alt

/-- A linear factor with its constant coefficient oriented positively. -/
def factor (N k i : ℕ) : ℝ[X] :=
  C (offset k + i) - C (N:ℝ) * X

def denom (t : ℕ) : ℝ[X] :=
  ∏ j ∈ range t, C ((j:ℝ)+1)⁻¹

def left (N k t : ℕ) : ℝ[X] :=
  denom t * ∏ j ∈ range t, factor N k j

def right (N k t r : ℕ) : ℝ[X] :=
  denom r * ∏ j ∈ range r, factor N k (t+(j+1))

/-- The normalized cardinal polynomial with the sign of its constant
coefficient removed. -/
def oriented (N k t : ℕ) : ℝ[X] :=
  left N k t * right N k t (order N k-t)

theorem alt_factor (N k i : ℕ) : Alt (factor N k i) :=
  Alt.linear (by unfold offset; positivity) (by positivity)

theorem alt_denom (t : ℕ) : Alt (denom t) :=
  Alt.prod t _ fun _ => Alt.const (by positivity)

theorem alt_left (N k t : ℕ) : Alt (left N k t) :=
  (alt_denom t).mul (Alt.prod t _ (alt_factor N k))

theorem alt_right (N k t r : ℕ) : Alt (right N k t r) :=
  (alt_denom r).mul (Alt.prod r _ fun _ => alt_factor N k _)

theorem alt_oriented (N k t : ℕ) : Alt (oriented N k t) :=
  (alt_left _ _ _).mul (alt_right _ _ _ _)

end TriangleMoments.LagInterpolation.Step
end
