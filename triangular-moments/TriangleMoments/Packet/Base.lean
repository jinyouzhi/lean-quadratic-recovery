import TriangleMoments.Signal.ParsevalBase
import TriangleMoments.Signal.Trace

/-! A positive-frequency packet and its real cosine mixing matrix. -/
noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand

def band (H : ℕ) := Icc H (3*H-1)
def nodes (H : ℕ) := Icc 1 (8*H)

/-- The multiplicities of a translated square of the Dirichlet kernel. -/
def triangle (H l : ℕ) : ℝ :=
  ∑ u ∈ range H, ∑ v ∈ range H, if H+u+v = l then (1:ℝ) else 0

def row (H l j : ℕ) : ℝ :=
  ((l:ℝ) * triangle H l / ((H:ℝ)^2 * Real.sqrt H)) * (tone (8*H) l j).re

def coeff (H : ℕ) (ε : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ nodes H, row H l j * ε j

def variance (H l : ℕ) : ℝ := ∑ j ∈ nodes H, row H l j ^ 2

end TriangleMoments.Packet
end
