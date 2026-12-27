import TriangleMoments.Signal.TraceForm
import TriangleMoments.Signal.CancelDataBand

namespace TriangleMoments

/-! The diagonal of the triangular form has a positive real trace.
The first difference contributes the sine of the carrier frequency. -/

noncomputable section
namespace FourierBand
open Cancellation Finset
open scoped Real

variable {N D r L K j : ℕ} {A : ℝ} {g : ℤ → ℝ} {s : Finset ℕ}

lemma trace_tone (hN : 0 < N) (j : ℕ) (i d : ℤ) :
    tone N j (i-d) * tone N j (N-i) = phase (-((j:ℝ)*d/N)) := by
  have hp : phase (j:ℝ) = 1 := by
    rw [phase, ← Complex.exp_nat_mul_two_pi_mul_I j]
    congr 1
    push_cast
    ring
  rw [tone, tone, ← CancelData.phase_plus]
  have he : (j:ℝ)*(↑(i-d) : ℝ)/N + (j:ℝ)*↑((N:ℤ)-i)/N =
      (j:ℝ) + -((j:ℝ)*d/N) := by
    push_cast
    field_simp
    ring
  rw [he, CancelData.phase_plus, hp, one_mul]

lemma trace_carrier (hN : 0 < N) (hg : Profile g N D r) (A : ℝ)
    (j : ℕ) (i d : ℤ) :
    (carrier N A tilt g j (i-d) * carrier N A tilt g j (N-i)).re =
      -Real.sin (2*π*((j:ℝ)*d/N)) * (g (i-d) * g i * amp N A j ^ 2) := by
  have he : carrier N A tilt g j (i-d) * carrier N A tilt g j (N-i) =
      tilt^2 * (tone N j (i-d) * tone N j (N-i)) *
        ((g (i-d) * g i * amp N A j ^ 2 : ℝ) : ℂ) := by
    rw [carrier, carrier, hg.symm, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [he, tilt_sq, trace_tone hN, Complex.re_mul_ofReal, neg_mul, Complex.neg_re,
    Complex.I_mul_re, neg_neg, phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
    mul_neg, Real.sin_neg]

lemma trace_entry (hN : 0 < N) (hg : Profile g N D r) (A : ℝ) (j : ℕ) (i : ℤ) :
    (atom N A tilt g j i * carrier N A tilt g j (N-i)).re =
      amp N A j ^ 2 * Real.sin (2*π*((j:ℝ)/N)) * (g i * g (i-1)) := by
  have h₀ := trace_carrier hN hg A j i 0
  have h₁ := trace_carrier hN hg A j i 1
  simp only [sub_zero, Int.cast_zero, mul_zero, zero_div, Real.sin_zero, neg_zero, zero_mul] at h₀
  rw [Int.cast_one, mul_one] at h₁
  rw [atom, sub_mul, Complex.sub_re, h₀, h₁]
  ring

theorem trace_diagonal (hN : 0 < N) (hg : Profile g N D r) (A : ℝ) (j : ℕ) :
    H N A g j j = amp N A j ^ 2 * Real.sin (2*π*((j:ℝ)/N)) *
      (∑ i ∈ Icc 1 N, g i * g (i-1)) := by
  rw [H, mul_sum]
  apply sum_congr rfl
  intro i _
  exact trace_entry hN hg A j i

lemma trace_plateau (hN : 128 ≤ N) (hg : Profile g N D r) :
    (N:ℝ)/10 ≤ ∑ i ∈ Icc 1 N, g i * g (i-1) := by
  let P := Icc (7*N/16 + 2) (9*N/16)
  have hc : N ≤ 10 * P.card := by
    unfold P
    rw [Nat.card_Icc]
    omega
  have hp : P ⊆ Icc 1 N := by
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  calc
    _ ≤ (P.card:ℝ) := by
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hc
    _ = ∑ _i ∈ P, (1:ℝ) := by simp
    _ = ∑ i ∈ P, g i * g (i-1) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_Icc] at hi
      rw [hg.plateau _ (by omega) (by omega), hg.plateau _ (by omega) (by omega), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hp fun i _ _ =>
      mul_nonneg (hg.unit i).1 (hg.unit _).1

lemma trace_sine (hN : 0 < N) (hj : 4*j ≤ N) :
    4*((j:ℝ)/N) ≤ Real.sin (2*π*((j:ℝ)/N)) := by
  have hx : 2*π*((j:ℝ)/N) ≤ π/2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (show 4*(j:ℝ) ≤ N by exact_mod_cast hj)
      Real.pi_pos.le
    linarith
  apply le_trans _ (Real.mul_le_sin (by positivity) hx)
  exact le_of_eq (by field_simp; ring)

lemma trace_single (hN : 128 ≤ N) (hj : 0 < j) (hj' : 4*j ≤ N)
    (hg : Profile g N D r) (A : ℝ) :
    (4/10:ℝ)*N*A^2*(j:ℝ)⁻¹ ≤ H N A g j j := by
  have hn : 0 < N := by omega
  have hp := trace_plateau hN hg
  rw [trace_diagonal hn hg]
  calc
    _ = amp N A j ^ 2 * (4*((j:ℝ)/N)) * ((N:ℝ)/10) := by
      rw [amp, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (trace_sine hn hj') (sq_nonneg _)) hp (by positivity)
      (mul_nonneg (sq_nonneg _) ((by positivity : 0 ≤ 4*((j:ℝ)/N)).trans (trace_sine hn hj')))

/-- The trace is bounded below before choosing the signs. -/
theorem trace_lower (hN : 128 ≤ N) (hL : 512 ≤ L) (_hLN : L ≤ N)
    (hK : 4*K ≤ N) (hs : s ⊆ Icc L K) (_hA : 0 ≤ A)
    (hg : Profile g N (radius N L) (L/18)) :
    (4/10:ℝ)*N*A^2*(∑ j ∈ s, (j:ℝ)⁻¹) ≤ ∑ j ∈ s, H N A g j j := by
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_Icc.mp (hs hj)
  exact trace_single hN (by omega) (by omega) hg A

end FourierBand
end

end TriangleMoments
