import TriangleMoments.Signal.TraceBase

namespace TriangleMoments

/-! The triangular gap is a quadratic form in the frequency signs.
The telescope uses the exact initial value of the primitive. -/

noncomputable section
namespace FourierBand
open Finset Cancellation

variable {N D r : ℕ} {g : ℤ → ℝ}

lemma trace_prefix (hg : Profile g N D r) (A : ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Icc 1 m, signal N A tilt g s σ j) = primitive N A tilt g s σ m := by
  have hg0 : g 0 = 0 := by
    by_contra h
    have := (hg.supp 0 h).1
    omega
  let w (i : ℕ) := primitive N A tilt g s σ i
  have h0 : w 0 = 0 := by simp [w, primitive, carrier, hg0]
  calc
    _ = ∑ j ∈ range m, (w (j+1) - w j) := by
      symm
      refine sum_nbij' (fun j => j+1) (fun j => j-1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range] at hj
        rw [mem_Icc]
        omega
      · intro j hj
        rw [mem_Icc] at hj
        rw [mem_range]
        omega
      · intro j _
        omega
      · intro j hj
        rw [mem_Icc] at hj
        omega
      · intro j _
        rw [signal_diff, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rfl
    _ = _ := by rw [sum_range_sub, h0, sub_zero]

lemma trace_gap (hg : Profile g N D r) (A : ℝ) (s : Finset ℕ) (σ : ℕ → ℝ) :
    G N A g s σ = ∑ i ∈ Icc 1 N,
      (signal N A tilt g s σ i * primitive N A tilt g s σ ((N:ℤ)-i)).re := by
  rw [G, Moments.triangular, Moments.triangular, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  rw [← sum_sub_distrib, ← Nat.cast_sub hi.2, ← trace_prefix hg, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Complex.mul_re]
  rfl

theorem trace_form (hg : Profile g N D r) (A : ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) :
    G N A g s σ = ∑ j ∈ s, ∑ k ∈ s, H N A g j k * σ j * σ k := by
  rw [trace_gap hg]
  simp only [signal, primitive, H, sum_mul_sum, Complex.re_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end FourierBand
end

end TriangleMoments
