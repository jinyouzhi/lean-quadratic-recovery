import TriangleMoments.Sharp
import TriangleMoments.Rate.BudgetExamples

/-! Floor effects and the fine risk at logarithmically reduced bit budgets. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter
variable {N b : ℕ} {d : ℝ}

/-- Multiplicative control of the effective spatial resolution N/(1+b).
The hypotheses in the sharp rate hold eventually for these budgets. -/
theorem log_resolution (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 20 ≤ Real.log N ∧ 128 * logBits d N ≤ N ∧
      Real.log N ^ d / 2 ≤ (N:ℝ) / (1+(logBits d N:ℝ)) ∧
      (N:ℝ) / (1+(logBits d N:ℝ)) ≤ Real.log N ^ d := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (3:ℕ), hs.eventually (eventually_ge_atTop 20),
    hs.eventually ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 128)),
    log_bits_room (show d < d+1 by linarith)] with N hN hl hh hr
  change 20 ≤ Real.log N at hl
  change 128 ≤ Real.log N ^ d at hh
  have hp : 0 < Real.log N := by linarith
  have he : Real.log N ^ d ≤ N := by
    apply le_trans _ hr.1
    exact le_mul_of_one_le_left (by positivity) (by simp)
  let b := logBits d N
  have hb : (b:ℝ) ≤ (N:ℝ)/Real.log N^d := Nat.floor_le (by positivity)
  have hb' : (N:ℝ)/Real.log N^d < 1+(b:ℝ) := by
    rw [add_comm]
    exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hb
  rw [div_lt_iff₀ (by positivity)] at hb'
  refine ⟨hN,hl,?_,?_,?_⟩
  · have h : 128 * (b:ℝ) ≤ N := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b)).trans hb
    exact_mod_cast h
  · rw [le_div_iff₀ (by positivity)]
    change Real.log N ^ d / 2 * (1+(b:ℝ)) ≤ N
    linarith only [hb,he]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hb']

theorem fine_lipschitz_law (hN : 3 ≤ N) (hl : 20 ≤ Real.log N) (hd : d ≤ 2)
    (hlo : Real.log N ^ d / 2 ≤ (N:ℝ) / (1+(b:ℝ)))
    (hhi : (N:ℝ) / (1+(b:ℝ)) ≤ Real.log N ^ d) :
    (N:ℝ)*Real.log N^d / 4 ≤ Fine.rate N b ∧
    Fine.rate N b ≤ (N:ℝ)*Real.log N^d := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have he : Real.log N ^ d ≤ Real.log N ^ 2 := by
    have hg := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log N) hd
    rwa [Real.rpow_ofNat] at hg
  have hx : Fine.ratio N b ≤ 1 := by
    rw [Fine.ratio,div_mul_eq_div_div,div_le_one (Fine.transition_pos hN)]
    exact hhi.trans (he.trans (Packet.width_comparison hn hl).1)
  obtain ⟨h₁,h₂⟩ := And.intro (Fine.rate_above hN hx) (Fine.rate_upper hN b)
  rw [sq, mul_div_assoc] at h₁ h₂
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) N)]
  · exact h₂.trans (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg N))

end TriangleMoments.Risk
end
