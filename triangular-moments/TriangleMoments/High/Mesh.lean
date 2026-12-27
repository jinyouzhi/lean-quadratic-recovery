import TriangleMoments.High.BalancedLinear

/-! Integer-grid interpolation, with the full scale written in units
of a single normalized quadratic reading. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

def meshScale (N : ℕ) : ℝ := (8:ℝ)^N / N

def mesh (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ t ∈ range n, C (f (t+1)) * cardinalStep (n-1) t

def edgeTarget (N k i : ℕ) : ℝ :=
  (if 2*i ≤ N then 1 else 0) + (if 2*(i+k) ≤ N then 1 else 0) -
    2 * (if i+(i+k) ≤ N then 1 else 0)

def edgePoly (N k : ℕ) : ℝ[X] := mesh (N-k) (edgeTarget N k)

def edgeSign (N : ℕ) : ℝ := polarity N * (-1:ℝ)^(N/2-1)

def edgeValue (N k : ℕ) : ℝ := (edgePoly N k).eval (-(N:ℝ))

end TriangleMoments.LagInterpolation
end
