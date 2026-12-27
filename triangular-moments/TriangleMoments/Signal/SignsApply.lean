import TriangleMoments.Signal.SignsApplyEnergy

namespace TriangleMoments

/- Choose a common set of signs for the real and imaginary components,
   preserving the gain while controlling point values and progressions. -/
noncomputable section
namespace FourierBand
open Finset

theorem choose_ap {s : Finset ℕ} {g : ℤ → ℝ} {N K : ℕ} {A : ℝ} {τ : ℂ}
    (G : (ℕ → ℝ) → ℝ) (H : ℕ → ℕ → ℝ) {B M : ℝ}
    (hN : 3 ≤ N) (hA : A = Real.log N / 32)
    (hK : (K:ℝ)*(4*(Real.log N)^3) ≤ N)
    (hP : ∀ {I : Finset ℕ}, I ⊆ Icc 1 N →
      (∑ l ∈ s, ‖∑ i ∈ I, atom N A τ g l i‖^2) ≤ 128*A^2*I.card)
    (hS : ∀ i : ℕ, (∑ l ∈ s, ‖atom N A τ g l i‖^2) ≤ 64*A^2*K/N)
    (hB : 0 < B)
    (hG : ∀ σ : ℕ → ℝ, (∀ j, |σ j| = 1) →
      G σ = ∑ j ∈ s, ∑ k ∈ s, H j k * σ j * σ k)
    (hD : 2*B ≤ ∑ j ∈ s, H j j)
    (hM : ∀ σ : ℕ → ℝ, (∀ j, |σ j| = 1) → G σ ≤ M)
    (hsmall : 16*(N:ℝ)^4*2*Real.exp (-(20*Real.log N))*M < B) :
    ∃ σ : ℕ → ℝ, (∀ l, |σ l| = 1) ∧ GoodAP N (aRe N A τ g s σ) ∧
      GoodAP N (aIm N A τ g s σ) ∧ B ≤ G σ := by
  have hlog := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  have hR : 0 < 20*Real.log N := by positivity
  have hh : ((Probe.both N).card:ℝ)*2*Real.exp (-(20*Real.log N))*M < B := by
    by_cases hm : 0 ≤ M
    · apply lt_of_le_of_lt _ hsmall
      gcongr
      exact Probe.card_both hN
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hm)) hB
  obtain ⟨σ,hσ,hrows,hgain⟩ :=
    Signs.choose s (Probe.both N) (Probe.entry N A τ g) (fun q => Probe.bound N q.2)
      G H hR hB (fun q _ => Probe.bound_pos hN q) (Probe.energy hN hA hK hP hS) hG hD hM hh
  have hcomp (b : Bool) :
      GoodAP N (fun i => Probe.component b (signal N A τ g s σ i)) := by
    refine Probe.good_of_bounds _ fun q hq => ?_
    have he := hrows (b,q) (mem_product.mpr ⟨mem_univ _,hq⟩)
    rw [Probe.readout] at he
    exact he
  exact ⟨σ,hσ,hcomp true,hcomp false,hgain⟩

end FourierBand
end

end TriangleMoments
