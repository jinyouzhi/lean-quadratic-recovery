import TriangleMoments.High.LimitLUB
import TriangleMoments.High.LimitPulse

/-! The exact high-precision constant at fixed length. The limiting
radius is positive, with an explicit quadratic lower bound. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid
open scoped Topology

variable {N m : ℕ}

theorem unitRadius_nonneg (N : ℕ) : 0 ≤ unitRadius N := by
  obtain ⟨x,hx⟩ := unitGaps_nonempty N
  have hh := le_csSup (unitGaps_bounded N) hx
  obtain ⟨a,d,_,_,_,rfl⟩ := hx
  exact div_nonneg ((abs_nonneg _).trans hh) (by norm_num)

/-- Width m gives a lower bound Nm/4. Approaching the rounding threshold
from below avoids any assumption about equality at a half-integer. -/
theorem unitRadius_block_lower (hN : 3 ≤ N) (hw : 4*m ≤ N+1) :
    (N:ℝ)*m/4 ≤ unitRadius N := by
  by_cases hm : m = 0
  · simpa [hm] using unitRadius_nonneg N
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_contra! h
  let v := (unitRadius N + (N:ℝ)*m/4)/2
  have h₁ : unitRadius N < v := by unfold v; linarith only [h]
  have h₂ : v < (N:ℝ)*m/4 := by unfold v; linarith only [h]
  have hv := (unitRadius_nonneg N).trans_lt h₁
  let u := Real.sqrt (v/(m:ℝ)^2)
  have he : (m:ℝ)^2*u^2 = v := by
    unfold u
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hs : 4*(m:ℝ)*u^2 < (N:ℝ) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he,h₂]
  have hg := le_csSup (unitGaps_bounded N)
    (Blocks.unit_mem hN (by omega : 1 ≤ m) hw (by unfold u; positivity) hs)
  unfold unitRadius at h₁
  linarith only [h₁,he,hg]

/-- The maximal width in the block construction is positive for N ≥ 3. -/
theorem unitRadius_lower (hN : 3 ≤ N) :
    (N:ℝ)*(((N+1)/4:ℕ):ℝ)/4 ≤ unitRadius N :=
  unitRadius_block_lower hN (by omega)

/-- A floor-free lower bound, valid even at N = 3. -/
theorem unitRadius_quadratic (hN : 3 ≤ N) :
    (N:ℝ)^2/24 ≤ unitRadius N := by
  have hm : (N:ℝ) ≤ 6*(((N+1)/4:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 6*((N+1)/4) by omega)
  apply le_trans _ (unitRadius_lower hN)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N)]

/-- At fixed N the risk in units of the grid spacing increases to half
the supremal gap for all balanced unit-step pairs. The limit is positive
and finite. The statement makes no assertion about attainment. -/
theorem fixed_length_limit (hN : 3 ≤ N) :
    let C := sSup {z : ℝ | ∃ a d : Signal,
      (∑ i ∈ Icc 1 N, a i) = 0 ∧ (∑ i ∈ Icc 1 N, d i) = 0 ∧
      record N 1 a = record N 1 d ∧ |triangular N a - triangular N d| = z} / 2
    Monotone (fun b : ℕ => (2:ℝ)^b * risk N b) ∧
      Tendsto (fun b : ℕ => (2:ℝ)^b * risk N b) atTop (𝓝 C) ∧
      (N:ℝ)^2/24 ≤ C ∧ C ≤ (8:ℝ)^N :=
  ⟨grid_units_monotone hN, grid_units_limit hN, unitRadius_quadratic hN, unitRadius_upper N⟩

end TriangleMoments.Risk
end
