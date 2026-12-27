import TriangleMoments.Signal.MaxGainBase
import TriangleMoments.Signal.TraceBase

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A : ℝ}

/-- A uniform estimate even for choices of signs that violate the
    entry and progression constraints. -/
theorem tri_bound {a : ℕ → ℝ} (h : ∀ i, |a i| ≤ (N:ℝ)^3/8) :
    |Moments.triangular N a| ≤ (N:ℝ)^8/64 := by
  let u := (N:ℝ)^3/8
  have hu : 0 ≤ u := by unfold u; positivity
  have he (i : ℕ) : |∑ j ∈ Icc 1 (N-i), a i * a j| ≤ (N:ℝ)*(u*u) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 (N-i), u*u := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (h i) (h j) (abs_nonneg _) hu
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hu hu)
        exact_mod_cast (show (Icc 1 (N-i)).card ≤ N by rw [Nat.card_Icc]; omega)
  unfold Moments.triangular
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold u
  ring

theorem max_gain (hN : 3 ≤ N) (hK : 4*K ≤ N) (hs : s ⊆ Icc L K)
    (hA : A = Real.log N/32) (hg : ∀ i, |g i| ≤ 1) (σ : ℕ → ℝ)
    (hσ : ∀ i, |σ i| = 1) : G N A g s σ ≤ (N:ℝ)^8 := by
  have hm := band_signal hN hK hs hA tilt_unit hg hσ
  have hr : ∀ i, |aRe N A tilt g s σ i| ≤ (N:ℝ)^3/8 :=
    fun i => (Complex.abs_re_le_norm _).trans (hm i)
  have hi : ∀ i, |aIm N A tilt g s σ i| ≤ (N:ℝ)^3/8 :=
    fun i => (Complex.abs_im_le_norm _).trans (hm i)
  unfold G
  linarith only [(le_abs_self _).trans (tri_bound hr),
    (neg_le_abs _).trans (tri_bound hi),show 0 ≤ (N:ℝ)^8 by positivity]

end FourierBand
end

end TriangleMoments
