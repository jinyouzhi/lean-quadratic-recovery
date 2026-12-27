import TriangleMoments.High.Translated
import TriangleMoments.Interpolation.Exact

/-! Above the linear scale, interpolation and the obstruction bound the
correction to the fixed-grid exponent by at most eight times the length. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter
open scoped Topology

/-- At all budgets above the threshold the risk in units of one grid step
is bounded between two explicit exponentials in N, uniformly in b. -/
theorem high_sandwich :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, N/16384 ≤ b →
      (2:ℝ)^(N/16384) ≤ (2:ℝ)^b * risk N b ∧
      (2:ℝ)^b * risk N b ≤ (2:ℝ)^(8*N) := by
  filter_upwards [high_lower, eventually_ge_atTop (3:ℕ)] with N hl hN
  intro b hb
  refine ⟨hl b hb, ?_⟩
  have hn : (N:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  calc
    _ ≤ (2:ℝ)^b * ((N:ℝ)^2*(1/2)^b*2^(6*N)) :=
      mul_le_mul_of_nonneg_left (interpolation_upper hN b) (by positivity)
    _ = (N:ℝ)^2 * (2:ℝ)^(6*N) := by rw [div_pow,one_pow]; field_simp
    _ ≤ ((2:ℝ)^N)^2 * (2:ℝ)^(6*N) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, show N*2+6*N=8*N by omega]

/-- The limiting number of recovered bits per fractional bit is one for
every superlinear budget, without monotonicity assumptions. -/
theorem superlinear_exponent (bits : ℕ → ℕ)
    (hb : Tendsto (fun n : ℕ => (bits n:ℝ)/(n:ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => -(Real.log (risk n (bits n))) / ((bits n:ℝ)*Real.log 2))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [high_sandwich, eventually_ge_atTop (3:ℕ),
    hb.eventually (eventually_gt_atTop 1),
    hb.eventually (eventually_gt_atTop (8/ε))] with N h hN hn hδ
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  change 1 < (bits N:ℝ)/N at hn
  change 8/ε < (bits N:ℝ)/N at hδ
  rw [lt_div_iff₀ hn', one_mul] at hn
  have hbits : N < bits N := by exact_mod_cast hn
  have hb' : 0 < (bits N:ℝ) := hn'.trans hn
  have he : (8:ℝ)*N < ε*(bits N:ℝ) := by
    rw [div_lt_div_iff₀ hε hn'] at hδ
    rwa [mul_comm ε]
  obtain ⟨hl,hu⟩ := h (bits N) (by omega)
  have h1 : 1 ≤ (2:ℝ)^(bits N) * risk N (bits N) :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have hr := pos_of_mul_pos_right (zero_lt_one.trans_le h1) (by positivity)
  have hlo := Real.log_nonneg h1
  have hup := Real.log_le_log (zero_lt_one.trans_le h1) hu
  rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at hlo hup
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hup
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < (bits N:ℝ)*Real.log 2 := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
    linarith only [hup, mul_lt_mul_of_pos_right he h2]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
    linarith only [hlo,mul_pos hε hd]

end TriangleMoments.Risk
end
