import TriangleMoments.High.Needle

/-!
Each real affine factor has smallest modulus at the real point on a
vertical line. The same inequality holds for the entire cardinal basis.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

private lemma affine_product_re (z : ℂ) (s : Finset ℕ) (f : ℕ → ℝ[X])
    (hf : ∀ j, (aeval z (f j)).re = (f j).eval z.re) :
    |(∏ j ∈ s, f j).eval z.re| ≤ ‖aeval z (∏ j ∈ s, f j)‖ := by
  rw [eval_prod, map_prod, abs_prod, norm_prod]
  exact prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
    rw [← hf j]
    exact Complex.abs_re_le_norm _)

/-- Passing from a real sample to a complex one with the same real part
can only increase the absolute value of a cardinal basis polynomial. -/
theorem basis_re_le (N k t : ℕ) (z : ℂ) :
    |(basis N k t).eval z.re| ≤ ‖aeval z (basis N k t)‖ := by
  have hc (a : ℝ) : algebraMap ℝ ℂ a = (a:ℂ) := rfl
  rw [basis, eval_mul, map_mul, abs_mul, norm_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg _)
  all_goals
    apply affine_product_re
    intro j
    simp only [map_mul, map_sub, aeval_C, aeval_X, hc, eval_mul, eval_sub, eval_C, eval_X,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]

theorem cardinal_disk {n t : ℕ} (ht : t ≤ n) (z : ℂ) (x : ℕ) (hz : z.re = -(x:ℝ)) :
    (n.choose t:ℝ) * (x+n).choose n ≤ ‖Polynomial.aeval z (cardinalStep n t)‖ := by
  have h := (cardinalStep_negative ht x).trans (le_abs_self _)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hz] at h
  apply h.trans
  have hc (a : ℝ) : algebraMap ℝ ℂ a = (a:ℂ) := rfl
  rw [cardinalStep, eval_comp, aeval_comp]
  apply le_trans _ (basis_re_le _ _ _ _)
  simp only [map_mul, aeval_C, aeval_X, hc, eval_mul, eval_C, eval_X, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, le_refl]

end TriangleMoments.LagInterpolation
end
