import TriangleMoments.Packet.ScalesGain

/-! Frequency and amplitude selection for all budgets up to N/128. -/
noncomputable section
namespace TriangleMoments.Packet
open Risk Finset Filter

/-- Use all allowable powers of four starting at the first frequency.
If this lies past the logarithmic cutoff, retain one packet and reduce
its amplitude to meet the pointwise bound. -/
theorem scales :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ, 128*b ≤ N →
      ∃ (B : Finset ℕ) (M : ℕ) (A : ℝ),
        (∀ H ∈ B, packetFloor N b ≤ H ∧ H ≤ M) ∧
        (∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J) ∧ 12*M ≤ N ∧
        0 ≤ A ∧ A ≤ Real.log N/4096 ∧ A*Real.sqrt M ≤ Real.sqrt N/4096 ∧
        4 ≤ (N:ℝ)*A^2*B.card ∧ Fine.rate N b ≤ 2^42*((N:ℝ)*A^2*B.card) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2:ℕ)^27),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20),
    ht.eventually (logpow_bound (show (0:ℝ) < 1/8 by norm_num))] with N hN hl hp
  change 20 ≤ Real.log N at hl
  change Real.log N ^ 4 ≤ (N:ℝ)^((1:ℝ)/8) at hp
  have hn : (2:ℝ)^27 ≤ N := by exact_mod_cast hN
  have h1 : 1 < (N:ℝ) := by linarith
  have h2 : 0 < Real.log N := by linarith
  intro b hb
  let L := packetFloor N b
  have hL : 0 < L := lt_of_lt_of_le (by omega : 0 < 10*(1+b)) (le_max_right _ _)
  rcases le_or_gt ((L:ℝ) * Real.log N ^ 2) (N:ℝ) with hroom|hlarge
  · obtain ⟨B,M,hB,hsep,hcard,hM,hstop⟩ := four_powers hL hl hroom
    obtain ⟨hMN,hA⟩ := amplitude_limit hl hM
    exact ⟨B,M,Real.log N/4096,hB,hsep,hMN,by positivity,le_rfl,hA,
      early_gain hn hl hp hcard hstop⟩
  have he : L = 10*(1+b) := by
    apply max_eq_right
    by_contra! hg
    have he : L = leftEdge (1/2) N := max_eq_left hg.le
    rw [he] at hlarge
    exact (root_width h1 hl hp).not_gt hlarge
  have hMN : 12*L ≤ N := by omega
  obtain ⟨A,h₀,h₁,h₂,h₃,h₄⟩ := late_gain hn hl he (by omega) hlarge
  refine ⟨{L},L,A,?_,?_,hMN,h₀,h₁,h₂,?_⟩
  · intro H hH
    rw [mem_singleton.mp hH]
    exact ⟨le_rfl, le_rfl⟩
  · intro H hH J hJ h
    rw [mem_singleton.mp hH, mem_singleton.mp hJ] at h
    exact (lt_irrefl _ h).elim
  · simpa only [card_singleton, Nat.cast_one, mul_one] using And.intro h₃ h₄

end TriangleMoments.Packet
end
