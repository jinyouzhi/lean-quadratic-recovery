import TriangleMoments.High.CutOrder
import TriangleMoments.High.PadDef

/-! The last r linear factors of a cardinal polynomial can be
removed from an alternating prefix before any mass estimate. -/
noncomputable section
namespace TriangleMoments.LagInterpolation.Step
open Polynomial Finset

/-- Absolute orientation, with the final r factors removed.
Keep all the original normalization constants. -/
def core (N k r t : ℕ) : ℝ[X] :=
  left N k t * (denom (order N k-t) *
    ∏ j ∈ range (order N k-t-r), factor N k (t+(j+1)))

def sharedEnd (N k r : ℕ) : ℝ[X] :=
  ∏ j ∈ range r, factor N k (order N k-r+(j+1))

end TriangleMoments.LagInterpolation.Step
end
