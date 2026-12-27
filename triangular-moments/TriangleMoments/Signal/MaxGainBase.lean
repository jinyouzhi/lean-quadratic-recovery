import TriangleMoments.Signal.BandBase

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset Cancellation

variable {s : Finset ℕ} {N L K : ℕ} {A : ℝ}

theorem amp_sum_abs (hN : 3 ≤ N) (hK : 4*K ≤ N) (hs : s ⊆ Icc L K)
    (hA : A = Real.log N/32) :
    (∑ l ∈ s, |amp N A l|) ≤ (N:ℝ)^3/16 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le zero_lt_one hN'
  have hc : (s.card:ℝ) ≤ N := by
    have h := card_le_card hs
    rw [Nat.card_Icc] at h
    exact_mod_cast (show s.card ≤ N by omega)
  have ha : 0 ≤ A := hA.symm ▸ div_nonneg (Real.log_nonneg hN') (by norm_num)
  have ha' : A ≤ (N:ℝ)/32 := by
    rw [hA]
    exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos hn).trans
      (sub_le_self _ zero_le_one)) (by norm_num)
  have hr : Real.sqrt N ≤ (N:ℝ) := by
    nlinarith [Real.sq_sqrt hn.le, Real.sqrt_nonneg (N:ℝ)]
  have he (l : ℕ) : |amp N A l| ≤ (N:ℝ)/32*N := by
    by_cases hz : l = 0
    · rw [hz,amp,Nat.cast_zero,div_zero,abs_zero]
      positivity
    have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    rw [amp,abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hl).trans
      (mul_le_mul ha' hr (Real.sqrt_nonneg _) (by positivity))
  calc
    _ ≤ ∑ _l ∈ s, (N:ℝ)/32*N := sum_le_sum fun l _ => he l
    _ = (s.card:ℝ)*((N:ℝ)/32*N) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (N:ℝ)*(N/32*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (N:ℝ)^3 by positivity]

theorem amp_sum (hN : 3 ≤ N) (hK : 4*K ≤ N) (hs : s ⊆ Icc L K)
    (hA : A = Real.log N/32) :
    (∑ l ∈ s, amp N A l) ≤ (N:ℝ)^3 := by
  have h := amp_sum_abs hN hK hs hA
  exact (sum_le_sum fun l _ => le_abs_self (amp N A l)).trans
    (h.trans (div_le_self (by positivity) (by norm_num)))

variable {g : ℤ → ℝ} {τ : ℂ} {σ : ℕ → ℝ}

private theorem band_carrier (N : ℕ) (A : ℝ) (hτ : ‖τ‖ = 1)
    (hg : ∀ i, |g i| ≤ 1) (l : ℕ) (x : ℤ) :
    ‖carrier N A τ g l x‖ ≤ |amp N A l| := by
  rw [carrier,norm_mul,norm_mul,norm_mul,hτ,tone,phase_norm,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,one_mul,mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg x)

theorem band_signal (hN : 3 ≤ N) (hK : 4*K ≤ N) (hs : s ⊆ Icc L K)
    (hA : A = Real.log N/32) (hτ : ‖τ‖ = 1) (hg : ∀ i, |g i| ≤ 1)
    (hσ : ∀ i, |σ i| = 1) (x : ℤ) :
    ‖signal N A τ g s σ x‖ ≤ (N:ℝ)^3/8 := by
  unfold signal
  calc
    _ ≤ ∑ l ∈ s, ‖atom N A τ g l x * (σ l : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ s, (|amp N A l| + |amp N A l|) := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hσ,mul_one,atom]
      exact (norm_sub_le _ _).trans (add_le_add
        (band_carrier N A hτ hg l x) (band_carrier N A hτ hg l (x-1)))
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [amp_sum_abs hN hK hs hA]

end FourierBand
end

end TriangleMoments
