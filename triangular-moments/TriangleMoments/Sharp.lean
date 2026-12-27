import TriangleMoments.Packet.Selection
import TriangleMoments.Packet.Scales
import TriangleMoments.Fine.SharpUpper

/-! Matching minimax estimates, uniform up to a fixed fraction of N.
The rate uses the same natural logarithm and the same integer rounding
rule on both sides, including at exact half-integers. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid

/-- A pair with equal codes at every order and lag for each budget. -/
theorem sharp_collision :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 128*b ≤ N →
      ∃ a c : Signal, Model.Admissible N a ∧ Model.Admissible N c ∧
        record N ((1/2)^b) a = record N ((1/2)^b) c ∧
        Fine.rate N b / 2^45 ≤ |triangular N a - triangular N c| := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [parameters (le_refl (1/2:ℝ)) (by norm_num), Packet.scales,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20)] with N h hs hl
  change 20 ≤ Real.log N at hl
  intro b hb
  obtain ⟨B,M,A,hB,hsep,hM,hA,hA',ha,hgain,hcost⟩ := hs b hb
  let L := Packet.packetFloor N b
  have hstart : leftEdge (1/2) N ≤ L := le_max_left _ _
  have hbit : 10*b < L :=
    lt_of_lt_of_le (by omega) (le_max_right _ (10*(1+b)))
  have hL := h.start.trans hstart
  have hN := h.big
  have hsr : (leftEdge (1/2) N:ℝ) ≤ L := by exact_mod_cast hstart
  have hLN : L ≤ N := by
    have hh : B.Nonempty := by
      by_contra! he
      norm_num [he] at hgain
    obtain ⟨H,hH⟩ := hh
    have hbound : L ≤ H ∧ H ≤ M := hB H hH
    omega
  have hf : Packet.Family B L M := ⟨by omega,hB,hsep⟩
  have hroot := h.root.trans (pow_le_pow_left₀ (by positivity) hsr 2)
  have hroom : Real.log N ≤ (L:ℝ)/65536 := by linarith only [h.room,hsr]
  obtain ⟨a,c,h1,h2,hrec,hgap⟩ := hf.collision (by omega) hL hLN hM hl hA hA' ha
    hroot (h.logpow.trans hsr) hroom hgain hbit
  exact ⟨a,c,h1,h2,hrec,le_trans (by linarith only [hcost]) hgap⟩

/-- Uniform sharp order, including logarithmic and near-linear budgets. -/
theorem sharp_rate :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 128*b ≤ N →
      Fine.rate N b / 2^46 ≤ risk N b ∧ risk N b ≤ 21000000 * Fine.rate N b := by
  filter_upwards [sharp_collision, eventually_ge_atTop (3:ℕ)] with N hc hN
  intro b hb
  obtain ⟨a,c,h1,h2,hrec,hgap⟩ := hc b hb
  exact ⟨risk_of_gap hN h1 h2 hrec (le_trans (by ring_nf; exact le_rfl) hgap),
    Fine.sharp_upper hN (by omega)⟩

/-- Expanded statement for readers using the entry module alone. -/
theorem precision_law :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 128*b ≤ N →
      let R := Real.log (2*(N:ℝ))^2
      let F := (N:ℝ)*R*Real.log (1+(N:ℝ)/((1+(b:ℝ))*R))
      F / 2^46 ≤ risk N b ∧ risk N b ≤ 21000000 * F :=
  sharp_rate

end TriangleMoments.Risk
end
