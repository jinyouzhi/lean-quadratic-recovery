import Mathlib

namespace TriangleMoments

/-! Standalone finite windows. Definitions and elementary identities
adapted from Mbr18 by nero-oss, licensed under Apache-2.0.
See docs/PROVENANCE.md for the source revision and changes. -/
noncomputable section
namespace Windows
open Finset
open scoped Classical
/-- A signal restricted to indices 1 through N by each statistic. -/
abbrev Seq := ℕ → ℝ

/-- Quadratic sum on the triangle i+j ≤ t inside the N by N square. -/
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j

/-- Window of length h ending at x, with zero extension. -/
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j

theorem lo_log2 : 1/2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at this
  linarith

theorem hi_log2 : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem tile_D {a : Seq} {N h x : ℕ} :
    (∑ j ∈ range h, if x-j ∈ Icc 1 N then a (x-j) else 0) = D a N h x := by
  rw [← sum_filter,D]
  apply sum_nbij' (fun j => x-j) (fun i => x-i) <;>
    simp only [mem_filter,mem_range,mem_Icc,mem_Ioc] <;> intros <;> first | omega | trivial


/-- Energy budget in the logarithmic short-window model. -/
def LogEnergy (N : ℕ) (a : Seq) : Prop :=
 ∀ h ∈ Icc 1 N,
 (∑ x ∈ Icc 1 (N+h), (∑ j ∈ range h,
   if x-j ∈ Icc 1 N then a (x-j) else 0)^2) ≤
 256*h*N*(Real.log (2*(N:ℝ)/h))^2


/-- Uniform control of the mean square at each window length.
The parameter C absorbs any normalization in the application. -/
structure EnergyControl (N : ℕ) (a : Seq) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ {h : ℕ}, 1 ≤ h → h ≤ N →
    (∑ x ∈ Icc 1 (N+h), (D a N h x)^2) ≤ h*C/2

end Windows
end

end TriangleMoments
