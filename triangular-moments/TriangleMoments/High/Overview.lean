import TriangleMoments.High.Crossover
import TriangleMoments.High.Separation
import TriangleMoments.High.SpikeLower

/-! Bounds using the larger set of moments. This applies also to the
limit at fixed length, without assuming bounded balanced inputs there. -/
noncomputable section
namespace TriangleMoments.Risk
open LagInterpolation Filter

variable {N r : ℕ}

theorem pad_upper (hN : 8 ≤ N) (hr : 8*r ≤ N) (b : ℕ) :
    risk N b ≤ 3*N*(1/2:ℝ)^b*8^N*(4/5:ℝ)^r := by
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite (by omega : 3 ≤ N) b)
    (by positivity)).mp
  exact via_estimator (E:=linearRule N ((1/2)^b) (padFilters N r))
    (fun a _ => pad_rule hN hr (by positivity) a)

theorem unitRadius_pad (hN : 8 ≤ N) (hr : 8*r ≤ N) :
    unitRadius N ≤ 3*N*8^N*(4/5:ℝ)^r := by
  apply (unitRadius_isLUB (by omega : 3 ≤ N)).2
  rintro _ ⟨b,rfl⟩
  apply (mul_le_mul_of_nonneg_left (pad_upper hN hr b)
    (by positivity : 0 ≤ (2:ℝ)^b)).trans
  have h : (2:ℝ)^b * (1/2)^b = 1 := by rw [← mul_pow]; norm_num
  exact le_of_eq (by
    calc
      _ = ((2:ℝ)^b * (1/2)^b) * (3*N*8^N*(4/5:ℝ)^r) := by ring
      _ = _ := by rw [h,one_mul])

/-- The lower bound at the linear-precision edge also controls every
later grid. The upper bound uses at most floor(N/8)^2 extra coordinates. -/
theorem padded_sandwich :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      (3*(N:ℝ)/2^27) * (2:ℝ)^(min b (N/120)) ≤ (2:ℝ)^b*risk N b ∧
      (2:ℝ)^b*risk N b ≤ unitRadius N ∧
      unitRadius N ≤ min (8^N) (3*N*8^N*(4/5:ℝ)^(N/8)) := by
  filter_upwards [normalized_sandwich,eventually_ge_atTop (8:ℕ)] with N hs hN
  intro b
  obtain ⟨h₁,h₂,h₃⟩ := hs b
  exact ⟨h₁,h₂,le_min h₃ (unitRadius_pad hN (by omega))⟩

end TriangleMoments.Risk
end
