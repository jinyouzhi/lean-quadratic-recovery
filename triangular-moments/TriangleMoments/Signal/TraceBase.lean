import TriangleMoments.Signal.BandBase
import TriangleMoments.Signal.CancelEnvelope

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset

def tilt : ℂ := (1-Complex.I) / (Real.sqrt 2 : ℝ)

theorem tilt_sq : tilt^2 = -Complex.I := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tilt, div_pow, hr, sub_sq, Complex.I_sq]
  ring

theorem tilt_unit : ‖tilt‖ = 1 := by
  have h := congrArg norm tilt_sq
  rw [norm_pow, norm_neg, Complex.norm_I] at h
  nlinarith [norm_nonneg tilt]

def G (N : ℕ) (A : ℝ) (g : ℤ → ℝ) (s : Finset ℕ) (σ : ℕ → ℝ) : ℝ :=
  Moments.triangular N (aRe N A tilt g s σ) -
    Moments.triangular N (aIm N A tilt g s σ)

def H (N : ℕ) (A : ℝ) (g : ℤ → ℝ) (l k : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 N, (atom N A tilt g l i * carrier N A tilt g k ((N:ℤ) - i)).re

end FourierBand
end

end TriangleMoments
