import TriangleMoments.Signal.Cancel
import TriangleMoments.Observation

namespace TriangleMoments

/-! A single frequency and its first difference. The modulation uses
i/N rather than i/N-1/2, equivalently flipping every odd-index sign. -/
noncomputable section
namespace FourierBand
open Cancellation Finset

def amp (N : ℕ) (A : ℝ) (l : ℕ) : ℝ := A * Real.sqrt N / l
def tone (N l : ℕ) (x : ℤ) : ℂ := phase ((l:ℝ)*x/N)
def carrier (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (l : ℕ) (x : ℤ) : ℂ :=
  τ * (g x:ℂ) * amp N A l * tone N l x
def atom (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (l : ℕ) (x : ℤ) : ℂ :=
  carrier N A τ g l x - carrier N A τ g l (x-1)
def primitive (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (x : ℤ) : ℂ := ∑ l ∈ s, carrier N A τ g l x * σ l
def signal (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (x : ℤ) : ℂ := ∑ l ∈ s, atom N A τ g l x * σ l
def aRe (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (i : ℕ) : ℝ := (signal N A τ g s σ i).re
def aIm (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (i : ℕ) : ℝ := (signal N A τ g s σ i).im

theorem signal_diff (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (x : ℤ) : signal N A τ g s σ x =
    primitive N A τ g s σ x - primitive N A τ g s σ (x-1) := by
  simp only [signal,atom,primitive,sub_mul,sum_sub_distrib]

end FourierBand
end

end TriangleMoments
