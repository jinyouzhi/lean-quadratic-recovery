import TriangleMoments.Signal.MaxGainBound
import TriangleMoments.Signal.SignsApply
import TriangleMoments.Signal.EnergyProfile
import TriangleMoments.Signal.ParsevalAtom
import TriangleMoments.Signal.TraceForm

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset Cancellation

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A B : ℝ}

/-- A trace lower bound suffices to select signs satisfying the entry and
    progression bounds simultaneously for the two real signals. -/
theorem gain_from_trace (hN : 3 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N)
    (hK : 4*K ≤ N) (hs : s ⊆ Icc L K) (hA : A = Real.log N/32)
    (hg : Profile g N (radius N L) (L/18))
    (hB : 0 < B) (hdiag : 2*B ≤ ∑ j ∈ s, H N A g j j)
    (hsmall : 16*(N:ℝ)^4*2*Real.exp (-(20*Real.log N))*(N:ℝ)^8 < B)
    (hKA : (s.card:ℝ)*(4*(Real.log N)^3) ≤ N) :
    ∃ σ : ℕ → ℝ, (∀ l, |σ l| = 1) ∧ GoodAP N (aRe N A tilt g s σ) ∧
      GoodAP N (aIm N A tilt g s σ) ∧ B ≤ G N A g s σ := by
  have hL' : 1 ≤ L := by omega
  have ha : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  have hunit := profile_abs hg
  have hlip := profile_lip hL hLN hg
  refine choose_ap (G N A g s) (H N A g) hN hA hKA ?_ ?_ hB
    (fun σ _ => trace_form hg A s σ) hdiag (max_gain hN hK hs hA hunit) hsmall
  · intro I hI
    exact atom_parseval hN hL' hK hs ha tilt_unit hunit hlip hI
  · exact atom_single hL' hs ha tilt_unit hunit hlip

end FourierBand
end

end TriangleMoments
