import TriangleMoments.Signal.EnergyProfile
import TriangleMoments.Signal.EnergySum
import TriangleMoments.Signal.Parseval
import TriangleMoments.Signal.SignsApplyBase

namespace TriangleMoments

/-! The window and mean conditions hold deterministically. Only the
remaining pointwise and progression tests are needed from the signs. -/
noncomputable section
namespace FourierBand
open Finset Cancellation

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A : ℝ} {τ : ℂ} {σ : ℕ → ℝ}

private lemma projected (N : ℕ) (w : ℤ → ℂ) (p : ℂ →+ ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖)
    (hz : (∑ i ∈ Icc 1 N, w i) = 0)
    (he : ∀ h ∈ Icc 1 N,
      (∑ x ∈ Icc 1 (N+h), ‖∑ j ∈ range h,
        if x-j ∈ Icc 1 N then w (x-j : ℕ) else 0‖^2) ≤
        256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2)
    (hgood : GoodAP N (fun i => p (w i))) :
    Model.Admissible N (fun i => p (w i)) := by
  refine ⟨hgood.1, ?_, hgood.2, ?_⟩
  · rw [← map_sum, hz, map_zero]
  · intro h hh
    refine le_trans ?_ (he h hh)
    refine sum_le_sum fun x _ => ?_
    have hh' := hp (∑ j ∈ range h, if x-j ∈ Icc 1 N then w (x-j : ℕ) else 0)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    simpa only [map_sum, apply_ite p, map_zero] using hh'

theorem band_admissible (hN : 128 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N)
    (hK : 4*K ≤ N) (hs : s ⊆ Icc L K) (hA : A = Real.log N/32) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18)) (hσ : ∀ l, |σ l| = 1)
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hgoodRe : GoodAP N (aRe N A τ g s σ)) (hgoodIm : GoodAP N (aIm N A τ g s σ)) :
    Model.Admissible N (aRe N A τ g s σ) ∧ Model.Admissible N (aIm N A τ g s σ) := by
  have hA' : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  have he (h : ℕ) (hh : h ∈ Icc 1 N) :
      (∑ x ∈ Icc 1 (N+h), ‖∑ j ∈ range h,
        if x-j ∈ Icc 1 N then signal N A τ g s σ (x-j : ℕ) else 0‖^2) ≤
        256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 := by
    obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp hh
    simp_rw [complex_window hg]
    apply (primitive_parseval (by omega) (by omega) hK hs hA' hτ (profile_abs hg)
      (profile_lip hL hLN hg) h hh₁ hh₂ σ hσ).trans
    exact band_budget (by omega) hLN hK hs hA hroot hlog hh₁ hh₂
  exact ⟨projected N (signal N A τ g s σ) Complex.reAddGroupHom Complex.abs_re_le_norm
      (complex_zero_sum hg) he hgoodRe,
    projected N (signal N A τ g s σ) Complex.imAddGroupHom Complex.abs_im_le_norm
      (complex_zero_sum hg) he hgoodIm⟩

end FourierBand
end

end TriangleMoments
