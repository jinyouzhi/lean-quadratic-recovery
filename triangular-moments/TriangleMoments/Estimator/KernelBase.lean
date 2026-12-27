import Mathlib

namespace TriangleMoments

noncomputable section
namespace CutKernel

/-- The unnormalized polynomial kernel for an odd positive index. -/
def K (n : ℕ) : Polynomial ℝ := ((Polynomial.Chebyshev.T ℝ (n:ℤ)).divX)^4

/-- Its mass on the unit interval centered at zero. -/
def Z (n : ℕ) : ℝ := ∫ u in (-1:ℝ)..1, (K n).eval u

def density (n : ℕ) (u : ℝ) : ℝ := (K n).eval u / Z n

theorem K_nonneg (n : ℕ) (u : ℝ) : 0 ≤ (K n).eval u := by
  rw [K, Polynomial.eval_pow]
  positivity

theorem K_continuous (n : ℕ) : Continuous fun u => (K n).eval u :=
  (K n).continuous

end CutKernel
end

end TriangleMoments
