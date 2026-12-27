import Mathlib

/-! Transport a quadratic objective and linear constraints to a fresh
family of independent signs. Orthogonal rows diagonalize the trace. -/
noncomputable section
namespace TriangleMoments.Mixing
open Finset

variable {ι κ : Type*}

def apply (J : Finset κ) (U : ι → κ → ℝ) (ε : κ → ℝ) (i : ι) :=
  ∑ j ∈ J, U i j * ε j

def pull (I : Finset ι) (U : ι → κ → ℝ) (v : ι → ℝ) (j : κ) :=
  ∑ i ∈ I, v i * U i j

def quad (I : Finset ι) (U : ι → κ → ℝ) (F : ι → ι → ℝ) (j k : κ) :=
  ∑ x ∈ I, ∑ y ∈ I, F x y * U x j * U y k

theorem linear (I : Finset ι) (J : Finset κ) (U : ι → κ → ℝ)
    (v : ι → ℝ) (ε : κ → ℝ) :
    (∑ j ∈ J, pull I U v j * ε j) = ∑ i ∈ I, v i * apply J U ε i := by
  simp only [pull, apply, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem quadratic (I : Finset ι) (J : Finset κ) (U : ι → κ → ℝ)
    (F : ι → ι → ℝ) (ε : κ → ℝ) :
    (∑ x ∈ I, ∑ y ∈ I, F x y * apply J U ε x * apply J U ε y) =
    ∑ j ∈ J, ∑ k ∈ J, quad I U F j k * ε j * ε k := by
  conv_rhs => rw [sum_comm]
  simp only [quad, apply, sum_mul, mul_sum]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm (s:=I) (t:=J)]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm (s:=I) (t:=J)]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

variable {I : Finset ι} {J : Finset κ} {U : ι → κ → ℝ}
def Orthogonal (I : Finset ι) (J : Finset κ) (U : ι → κ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (∑ j ∈ J, U x j * U y j) = 0

theorem trace (hu : Orthogonal I J U) (F : ι → ι → ℝ) :
    (∑ j ∈ J, quad I U F j j) = ∑ x ∈ I, F x x * ∑ j ∈ J, U x j ^ 2 := by
  classical
  unfold quad
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · simp_rw [sq, mul_sum, mul_assoc]
  · intro y hy hne
    simp_rw [mul_assoc, ← mul_sum, hu x hx y hy (Ne.symm hne), mul_zero]

theorem energy (hu : Orthogonal I J U) (v : ι → ℝ) :
    (∑ j ∈ J, (pull I U v j)^2) = ∑ x ∈ I, (v x)^2 * ∑ j ∈ J, U x j ^ 2 := by
  have ht := trace hu (fun x y => v x * v y)
  simp_rw [← sq] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun j _ => ?_
  rw [pull, sq, sum_mul_sum, quad]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

end TriangleMoments.Mixing
end
