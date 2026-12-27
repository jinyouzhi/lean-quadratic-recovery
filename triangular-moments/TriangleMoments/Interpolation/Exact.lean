import TriangleMoments.Interpolation.UniformGrid
import TriangleMoments.Rate.Minimax

/-! Uniform interpolation gives an estimator for arbitrary bounded weights
on anti-diagonals.  Its cost is exponential in the signal length and linear
in the quantization step.  No arithmetic conditions on the signal are needed. -/

noncomputable section
namespace TriangleMoments
namespace Interpolation
open Finset Windows Moments FixedGrid

variable {N : ℕ} {q B : ℝ}

/-- Weighted anti-diagonal statistic on the entire square of indices. -/
def statistic (N : ℕ) (f : ℕ → ℝ) (a : Signal) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f (i+j) * (a i * a j)

theorem exact_weight (hN : 0 < N) (f : ℕ → ℝ) (a : Signal) :
    weighted a N (grid (2*N) f) = statistic N f a := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hu : i+j ≤ 2*N := by
    have h1 := mem_Icc.mp hi
    have h2 := mem_Icc.mp hj
    omega
  have he := grid_eval (by omega : 0 < 2*N) hu f
  push_cast at he
  rw [he]

/-- Arbitrary bounded anti-diagonal weights at a fixed quantization step. -/
theorem estimator (hN : 3 ≤ N) (hq : 0 < q) (f : ℕ → ℝ) (hf : ∀ t ≤ 2*N, |f t| ≤ B) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - statistic N f a| ≤ (N:ℝ)^2*q*(B*2^(6*N)) := by
  obtain ⟨E,hE⟩ := implement hN hq (grid (2*N) f)
  refine ⟨E, fun a => ?_⟩
  rw [← exact_weight (by omega) f a]
  apply (hE a).trans
  have he : (8:ℝ)^(2*N) = (2:ℝ)^(6*N) := by
    rw [show (8:ℝ)=2^3 by norm_num, ← pow_mul, ← Nat.mul_assoc]
  have hm := grid_mass f hf
  rw [he] at hm
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem triangle (N : ℕ) (a : Signal) :
    statistic N (fun t => if t ≤ N then 1 else 0) a = triangular N a := by
  refine sum_congr rfl fun i hi => ?_
  have hs : (Icc 1 N).filter (fun j => i+j ≤ N) = Icc 1 (N-i) := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, hs]

/-- All real inputs, with no growth, balance or window hypotheses. -/
theorem triangle_estimator (hN : 3 ≤ N) (hq : 0 < q) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - triangular N a| ≤ (N:ℝ)^2*q*2^(6*N) := by
  have h := estimator (B:=1) hN hq (fun t => if t ≤ N then 1 else 0)
    (by intro t _; split <;> norm_num)
  simpa only [triangle, one_mul] using h

end Interpolation

namespace Risk
open FixedGrid Moments

/-- Exponential bound for high precision, uniform in the bit budget. -/
theorem interpolation_upper {N : ℕ} (hN : 3 ≤ N) (b : ℕ) :
    risk N b ≤ (N:ℝ)^2*(1/2)^b*2^(6*N) := by
  obtain ⟨E,hE⟩ := Interpolation.triangle_estimator hN (by positivity : 0 < (1/2:ℝ)^b)
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) (by positivity)).mp
  exact via_estimator (E:=E) (fun a _ => hE a)

end Risk
end TriangleMoments
end
