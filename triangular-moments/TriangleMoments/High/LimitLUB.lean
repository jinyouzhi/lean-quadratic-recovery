import TriangleMoments.High.LimitGaps

/-! The fixed-length resolution limit is a least upper bound. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid
open scoped Topology

variable {N : ℕ}

/-- Composing with the coarser-grid simulation is enough for monotonicity.
There is no assumption that the rounding partitions are nested. -/
theorem grid_units_monotone (hN : 3 ≤ N) :
    Monotone (fun b : ℕ => (2:ℝ)^b * risk N b) := by
  intro b c hbc
  simpa only [Nat.add_sub_of_le hbc] using grid_units_mono hN b (c-b)

/-- The unit-grid radius of the balanced subspace bounds every finite budget. -/
theorem grid_units_le_unitRadius (N b : ℕ) : (2:ℝ)^b * risk N b ≤ unitRadius N := by
  rw [risk_eq_half_gap, ←mul_div_assoc, unitRadius, gapSup]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← le_div_iff₀' (by positivity)]
  apply csSup_le (pairGaps_nonempty N b)
  intro x hx
  rw [le_div_iff₀' (by positivity)]
  exact le_csSup (unitGaps_bounded N) (grid_gap_mem_unitGaps hx)

/-- The radius on all balanced signals is exactly the supremum of the
normalized risks, not just a uniform upper bound. -/
theorem unitRadius_isLUB (hN : 3 ≤ N) :
    IsLUB (Set.range fun b : ℕ => (2:ℝ)^b * risk N b) (unitRadius N) := by
  constructor
  · rintro _ ⟨b,rfl⟩
    exact grid_units_le_unitRadius N b
  · intro u hu
    rw [unitRadius, div_le_iff₀ (by norm_num)]
    apply csSup_le (unitGaps_nonempty N)
    intro x hx
    obtain ⟨b,y,hy,rfl⟩ := (unit_gap_eventually hN hx).exists
    have hb : (2:ℝ)^b * risk N b ≤ u := hu (Set.mem_range_self b)
    rw [risk_eq_half_gap,gapSup] at hb
    have hy' := le_csSup (pairGaps_bounded N b) hy
    linarith only [hb,mul_le_mul_of_nonneg_left hy' (show (0:ℝ) ≤ 2^b by positivity)]

/-- At any fixed length the limiting constant is half the supremal target
gap for balanced signals with identical records at step one. -/
theorem grid_units_limit (hN : 3 ≤ N) :
    Tendsto (fun b : ℕ => (2:ℝ)^b * risk N b) atTop (𝓝 (unitRadius N)) :=
  tendsto_atTop_isLUB (grid_units_monotone hN) (unitRadius_isLUB hN)

end TriangleMoments.Risk
end
