import TriangleMoments.Examples.LogWide

/-! The phase transition for b = ⌊N / logᵈ N⌋, including the endpoint d = 2. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter

/-- The rate at each fixed positive logarithmic exponent. -/
def logLaw (d : ℝ) (N : ℕ) : ℝ :=
  if d ≤ 2 then (N:ℝ)*(Real.log N)^d else logScale N

/-- At and below the critical exponent the Lipschitz scale is sharp. -/
theorem logarithmic_low {d : ℝ} (hd : 0 < d) (hu : d ≤ 2) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.log N^d / 2^48 ≤ risk N (logBits d N) ∧
      risk N (logBits d N) ≤ 21000000*((N:ℝ)*Real.log N^d) := by
  filter_upwards [sharp_rate, log_resolution hd] with N hs h
  obtain ⟨hN,hl,hb,hlo,hhi⟩ := h
  obtain ⟨hr,hr'⟩ := hs _ hb
  obtain ⟨h₁,h₂⟩ := fine_lipschitz_law hN hl hu hlo hhi
  constructor
  · linarith only [hr,h₁]
  · linarith only [hr',h₂]

/-- Above the critical exponent the additional factor is log log N. -/
theorem logarithmic_high {d : ℝ} (hd : 2 < d) :
    ∀ᶠ N : ℕ in atTop, ((d-2)/2^47)*logScale N ≤ risk N (logBits d N) ∧
      risk N (logBits d N) ≤ (84000000*(d+1))*logScale N := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  filter_upwards [sharp_rate, log_resolution (by linarith : 0 < d),
    hs.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_ge_atTop (6/(d-2)))] with N hsharp h hy hy'
  obtain ⟨hN,hl,hb,hlo,hhi⟩ := h
  obtain ⟨hr,hr'⟩ := hsharp _ hb
  obtain ⟨h₁,h₂⟩ := fine_wide_law hN hl hd hy hy' hlo hhi
  constructor
  · linarith only [hr,h₁]
  · linarith only [hr',h₂]

/-- Two-sided minimax order for every fixed d > 0. -/
theorem logarithmic_law {d : ℝ} (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c*logLaw d N ≤ risk N (logBits d N) ∧
      risk N (logBits d N) ≤ C*logLaw d N := by
  rcases le_or_gt d 2 with hu|hu
  · refine ⟨1/2^48,21000000,by positivity,by positivity,?_⟩
    filter_upwards [logarithmic_low hd hu] with N h
    rw [logLaw,ite_eq_left hu]
    exact ⟨le_trans (by ring_nf; exact le_rfl) h.1,h.2⟩
  have hp := sub_pos.mpr hu
  refine ⟨(d-2)/2^47,84000000*(d+1),by positivity,by positivity,?_⟩
  filter_upwards [logarithmic_high hu] with N h
  rw [logLaw,ite_eq_right hu.not_ge]
  exact h

end TriangleMoments.Risk
end
