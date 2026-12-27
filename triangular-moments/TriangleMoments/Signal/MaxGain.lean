import TriangleMoments.Signal.MaxGainPoint
import TriangleMoments.Signal.Trace
import TriangleMoments.Signal.Energy

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset Cancellation

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A B : ℝ}

/-- A single choice of signs gives two admissible real signals whose
    triangular counts differ by at least the target gain. -/
theorem gain_exists (hN : 256 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N)
    (hK : 4*K ≤ N) (hs : s ⊆ Icc L K) (hA : A = Real.log N/32)
    (hg : Profile g N (radius N L) (L/18))
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hB : 0 < B)
    (hdiag : 2*B ≤ (4/10:ℝ)*N*A^2*(∑ j ∈ s, (j:ℝ)⁻¹))
    (hsmall : 16*(N:ℝ)^4*2*Real.exp (-(20*Real.log N))*(N:ℝ)^8 < B)
    (hKA : (s.card:ℝ)*(4*(Real.log N)^3) ≤ N) :
    ∃ σ : ℕ → ℝ, (∀ l, |σ l| = 1) ∧ Model.Admissible N (aRe N A tilt g s σ) ∧
      Model.Admissible N (aIm N A tilt g s σ) ∧ B ≤ G N A g s σ := by
  have hN' : 128 ≤ N := by omega
  have ha : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  have ht := trace_lower hN' hL hLN hK hs ha hg
  obtain ⟨σ,hσ,hr,hi,hgain⟩ :=
    gain_from_trace (by omega : 3 ≤ N) hL hLN hK hs hA hg hB (hdiag.trans ht) hsmall hKA
  obtain ⟨hr',hi'⟩ :=
    band_admissible hN' hL hLN hK hs hA tilt_unit hg hσ hroot hlog hr hi
  exact ⟨σ,hσ,hr',hi',hgain⟩

end FourierBand
end

end TriangleMoments
