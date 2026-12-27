import TriangleMoments.Interpolation.Cardinal

/-! Polynomial interpolation of bounded data on a uniform finite grid. -/

noncomputable section
namespace TriangleMoments.Interpolation
open Polynomial Finset CutKernel

variable {m u : ℕ} {B : ℝ}

/-- Interpolate the first m+1 values of f at nodes t/m. -/
def grid (m : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ t ∈ range (m+1), C (f t) * cardinal m t

theorem grid_eval (hm : 0 < m) (hu : u ≤ m) (f : ℕ → ℝ) :
    (grid m f).eval ((u:ℝ)/m) = f u := by
  unfold grid
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, cardinal_eval hm hu, mul_ite, mul_one, mul_zero]
  simp [sum_ite_eq, Nat.lt_succ_of_le hu]

/-- Explicit coefficient bound before estimating the central binomial coefficient. -/
theorem mass_binomial (f : ℕ → ℝ) (hf : ∀ t ≤ m, |f t| ≤ B) :
    mass (grid m f) ≤ B * (m+m).choose m * (2:ℝ)^m := by
  apply (mass_sum _ _).trans
  calc
    _ ≤ ∑ t ∈ range (m+1), B * ((m+m).choose m:ℝ) * m.choose t := by
      apply sum_le_sum
      intro t ht
      have h := Nat.lt_succ_iff.mp (mem_range.mp ht)
      apply (mass_C_mul _ _).trans
      rw [mul_assoc]
      exact mul_le_mul (hf t h) (cardinal_mass h) (mass_nonneg _) ((abs_nonneg _).trans (hf t h))
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

/-- The absolute coefficient norm grows by at most 8^m relative to the
supremum norm of the data, with no assumption on variation or smoothness. -/
theorem grid_mass (f : ℕ → ℝ) (hf : ∀ t ≤ m, |f t| ≤ B) :
    mass (grid m f) ≤ B * (8:ℝ)^m := by
  have hB := (abs_nonneg _).trans (hf 0 (Nat.zero_le _))
  have hc : ((m+m).choose m:ℝ) ≤ (2:ℝ)^(m+m) := by exact_mod_cast Nat.choose_le_two_pow _ _
  apply (mass_binomial f hf).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hB) (by positivity)).trans_eq
  rw [pow_add, mul_assoc B, ← mul_pow, ← mul_pow]
  norm_num

end TriangleMoments.Interpolation
end
