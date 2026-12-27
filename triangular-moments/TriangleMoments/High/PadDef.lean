import TriangleMoments.High.LagGrid

noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial

/-- A normalized zero of order r at -1 appended to a cardinal polynomial. -/
def padded (N k t r : ℕ) : ℝ[X] :=
  basis N k t * ((C (1+Moments.midpoint N k (t+1))⁻¹ * (1+X))^r)

end TriangleMoments.LagInterpolation
end
