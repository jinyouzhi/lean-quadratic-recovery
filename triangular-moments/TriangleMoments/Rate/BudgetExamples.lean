import TriangleMoments.Rate.Uniform

namespace TriangleMoments

/-! Bit budgets with logarithmic and polynomial savings. -/
noncomputable section
namespace Risk
open Real Filter Asymptotics
variable {N b : ℕ} {d r β : ℝ}

theorem matching (hd : 3 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (1+(b:ℝ)) * (Real.log N)^d ≤ N →
      c*rate N b ≤ risk N b ∧ risk N b ≤ 524288*rate N b := by
  let s := min (1/4:ℝ) ((d-3)/(2*d))
  have hd0 : 0 < d := by linarith
  have hs : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hd' : 3 ≤ (1-2*s)*d := by
    have hh : s ≤ (d-3)/(2*d) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  exact ⟨s/20480,by positivity,uniform_rate hd hs (min_le_left _ _) hd'⟩

def logBits (d : ℝ) (N : ℕ) := ⌊(N:ℝ)/(Real.log N)^d⌋₊
def logScale (N : ℕ) := (N:ℝ)*Real.log N^2 * Real.log (Real.log N)

theorem log_bits_room (h : r < d) :
    ∀ᶠ N : ℕ in atTop, (1+(logBits d N:ℝ))*(Real.log N)^r ≤ N ∧
      r*Real.log (Real.log N) ≤ logRatio N (logBits d N) ∧
      logRatio N (logBits d N) ≤ d*Real.log (Real.log N) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually
      ((tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop 2)),
    ht.eventually ((isLittleO_log_rpow_rpow_atTop d (show (0:ℝ)<1 by norm_num)).bound
      (show (0:ℝ)<1 by norm_num))] with N hN hh hc
  have h0 : (0:ℝ) < N := by positivity
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  change 2 ≤ Real.log N^(d-r) at hh
  change ‖Real.log N^d‖ ≤ 1 * ‖(N:ℝ)^(1:ℝ)‖ at hc
  rw [Real.rpow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos h0] at hc
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hh
  let b := logBits d N
  have hb : (b:ℝ) ≤ (N:ℝ)/Real.log N^d := Nat.floor_le (by positivity)
  have hb' : (N:ℝ)/Real.log N^d < 1+(b:ℝ) := by
    rw [add_comm]
    exact Nat.lt_floor_add_one _
  have hy : (1:ℝ) ≤ (N:ℝ)/Real.log N^d := (one_le_div (by positivity)).mpr hc
  have hb2 : (1+(b:ℝ))*Real.log N^r ≤ N := by
    calc
      _ ≤ (2*((N:ℝ)/Real.log N^d))*Real.log N^r := by
        exact mul_le_mul_of_nonneg_right (by linarith only [hb,hy]) (by positivity)
      _ = ((N:ℝ)/Real.log N^d)*(2*Real.log N^r) := by ring
      _ ≤ ((N:ℝ)/Real.log N^d)*Real.log N^d :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨hb2,?_,?_⟩
  · unfold logRatio
    rw [← Real.log_rpow hp,Real.log_le_log_iff (by positivity) (by positivity),
      le_div_iff₀ (by positivity),mul_comm]
    exact hb2
  unfold logRatio
  rw [← Real.log_rpow hp,Real.log_le_log_iff (by positivity) (by positivity),
    div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hb'.le

theorem polylog_rate (hd : 3 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*logScale N ≤ risk N (logBits d N) ∧
      risk N (logBits d N) ≤ (524288*d)*logScale N := by
  let r := (3+d)/2
  have hr : 3 < r := by unfold r; linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨c,hc,hu⟩ := matching hr
  refine ⟨c*r,by positivity,?_⟩
  filter_upwards [hu,log_bits_room (by unfold r;linarith : r < d)] with N hh h
  obtain ⟨hlo,hhi⟩ := hh _ h.1
  have h1 := mul_le_mul_of_nonneg_left h.2.1
    (by positivity : 0 ≤ c*((N:ℝ)*Real.log N^2))
  have h2 := mul_le_mul_of_nonneg_left h.2.2
    (by positivity : 0 ≤ 524288*((N:ℝ)*Real.log N^2))
  unfold rate at hlo hhi
  unfold logScale
  constructor <;> linarith only [hlo,hhi,h1,h2]

theorem log_suffices (d : ℝ) : recovers (logBits d) := by
  apply (criterion _).mpr
  apply (equivalence _).mp
  intro β hβ hb
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ht.eventually ((isLittleO_log_rpow_rpow_atTop d (sub_pos.mpr hb)).bound
      (show (0:ℝ)<1/4 by norm_num))] with N hN hc
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have h0 : (0:ℝ) < N := by positivity
  have hp : 0 < Real.log N := Real.log_pos hn
  change ‖Real.log N^d‖ ≤ 1/4 * ‖(N:ℝ)^(1-β)‖ at hc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),
    Real.rpow_sub h0,Real.rpow_one] at hc
  have hl : 4*(N:ℝ)^β ≤ (N:ℝ)/Real.log N^d := by
    rw [le_div_iff₀ (by positivity)]
    have hh : 4*Real.log N^d ≤ (N:ℝ)/(N:ℝ)^β := by linarith only [hc]
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  have hu : (N:ℝ)/Real.log N^d < (logBits d N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hl,hu,Real.one_le_rpow hn.le hβ]

theorem power_fails (hβ : 0 ≤ β) (hb : β < 1) :
    ¬ recovers (fun n : ℕ => ⌊(n:ℝ)^β⌋₊) := by
  intro h
  obtain ⟨n,hn⟩ := ((equivalence _).mpr ((criterion _).mp h) β hβ hb).exists
  exact (not_lt_of_ge (Nat.floor_le (by positivity : (0:ℝ)≤(n:ℝ)^β))) hn

end Risk
end

end TriangleMoments
