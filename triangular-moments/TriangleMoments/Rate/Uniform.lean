import TriangleMoments.Rate.MovingBand

namespace TriangleMoments

/-! Matching rates up to constants in a range that goes beyond
all fixed power laws b ≤ N^β with β < 1. -/
noncomputable section
namespace Risk
open Real Filter
variable {N b : ℕ} {d s : ℝ}

def logRatio (N b : ℕ) := Real.log ((N:ℝ)/(1+(b:ℝ)))
def rate (N b : ℕ) := (N:ℝ)*Real.log N^2*logRatio N b

theorem floor_room (hn : 1 < (N:ℝ)) (hl : 20 ≤ Real.log N)
    (hp : Real.log N^4 ≤ (N:ℝ)^((1:ℝ)/8))
    (hs : 0 < s) (hs' : s ≤ 1/4) (hr : 13 ≤ s*logRatio N b)
    (hx : 3*Real.log (Real.log N) ≤ (1-2*s)*logRatio N b) :
    s*logRatio N b ≤ margin N b - 1 := by
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < Real.log N := by linarith
  have hr0 : 0 ≤ logRatio N b := nonneg_of_mul_nonneg_right (by linarith) hs
  have hu : logRatio N b ≤ Real.log N := by
    unfold logRatio
    rw [Real.log_div h0.ne' (by positivity)]
    exact sub_le_self _ (Real.log_nonneg (by simp))
  have hlp := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_rpow h0] at hlp
  push_cast at hlp
  unfold margin firstFrequency
  rw [Real.log_div h0.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  rcases le_total (leftEdge (1/2) N) (1024*(1+b)) with h|h
  · have hf : (leftEdge (1/2) N:ℝ) ≤ 1024*(1+(b:ℝ)) := by exact_mod_cast h
    rw [max_eq_right hf,Real.log_mul (by norm_num) (by positivity),
      show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
    push_cast
    have hu' : logRatio N b = Real.log N - Real.log (1+(b:ℝ)) :=
      Real.log_div h0.ne' (by positivity)
    linarith only [hr,hx,hu',Windows.hi_log2]
  have hf : 1024*(1+(b:ℝ)) ≤ (leftEdge (1/2) N:ℝ) := by exact_mod_cast h
  rw [max_eq_left hf]
  have hl' : (leftEdge (1/2) N:ℝ) < (N:ℝ)^((1:ℝ)/2)+1 := Nat.ceil_lt_add_one (by positivity)
  have hm : (N:ℝ)^((1:ℝ)/2) ≤ leftEdge (1/2) N := Nat.le_ceil _
  have hv := Real.one_le_rpow hn.le (show (0:ℝ)≤1/2 by norm_num)
  have ht := Real.log_le_log (show 0 < (leftEdge (1/2) N:ℝ) by linarith)
    (show (leftEdge (1/2) N:ℝ) ≤ 2*(N:ℝ)^((1:ℝ)/2) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow h0] at ht
  linarith only [hr,ht,hlp,Windows.hi_log2,hu,hl,Real.log_nonneg (show 1 ≤ Real.log N by linarith),mul_le_mul_of_nonneg_right hs' hr0]

theorem upper_rate_band (hn : 3 ≤ N) (ht : 2 ≤ logRatio N b) :
    risk N b ≤ 524288*rate N b := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < Real.log N := Real.log_pos (by linarith)
  have h2 : 0 ≤ Real.log (2*N) := Real.log_nonneg (by linarith)
  have he : Real.log (2*N) ≤ 2*Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by linarith)]
  let y := (N:ℝ)/(1+(b:ℝ))
  have hy : 0 < y := by unfold y; positivity
  change 2 ≤ Real.log y at ht
  have hp : 1 ≤ y := by linarith [Real.log_le_sub_one_of_pos hy]
  have hh := Real.log_le_log (show 0 < 1+y by positivity) (show 1+y ≤ 2*y by linarith)
  rw [Real.log_mul (by norm_num) hy.ne'] at hh
  have hx : 1+Real.log (1+y) ≤ 2*logRatio N b := by
    change _ ≤ 2*Real.log y
    linarith only [Windows.hi_log2,hh,ht]
  have hlog : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  apply le_trans (upper_risk hn b)
  change 65536*N*Real.log (2*N)^2*(1+Real.log (1+y)) ≤ _
  calc
    _ ≤ 65536*N*(2*Real.log N)^2*(2*logRatio N b) := by gcongr
    _ = _ := by unfold rate; ring

theorem uniform_rate (hd : 3 < d) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hd' : 3 ≤ (1-2*s)*d) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (1+(b:ℝ)) * (Real.log N)^d ≤ N →
      (s/20480)*rate N b ≤ risk N b ∧ risk N b ≤ 524288*rate N b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos : 0 < d := by linarith
  have hdpos : 0 < 1-2*s := by linarith
  filter_upwards [uniform_lower,eventually_ge_atTop (3:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20),
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop (13/(s*d))),ht.eventually (logpow_bound (show (0:ℝ)<1/8 by norm_num))]
    with N hlo hN hl hm hp
  change 20 ≤ Real.log N at hl
  change 13/(s*d) ≤ Real.log (Real.log N) at hm
  rw [div_le_iff₀ (by positivity)] at hm
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog : 0 < Real.log N := by linarith
  have hll : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith)
  intro b hb
  have ht' : d*Real.log (Real.log N) ≤ logRatio N b := by
    unfold logRatio
    rw [← Real.log_rpow hlog,Real.log_le_log_iff (by positivity) (by positivity),
      le_div_iff₀ (by positivity),mul_comm]
    exact hb
  have h13 : 13 ≤ s*logRatio N b := by
    linarith only [mul_le_mul_of_nonneg_left ht' hs.le,hm]
  have h4 : 3*Real.log (Real.log N) ≤ (1-2*s)*logRatio N b := by
    linarith only [mul_le_mul_of_nonneg_right hd' hll,
      mul_le_mul_of_nonneg_left ht' hdpos.le]
  have hr := floor_room hn hl hp hs hs' h13 h4
  have hr0 : 0 ≤ logRatio N b := nonneg_of_mul_nonneg_right (by linarith) hs
  have h2 : 2 ≤ logRatio N b := by linarith [mul_le_mul_of_nonneg_right hs' hr0]
  refine ⟨?_,upper_rate_band hN h2⟩
  apply le_trans _ (hlo b)
  rw [show s/20480*rate N b = (N:ℝ)*Real.log N^2*(s*logRatio N b)/20480 by
    unfold rate;ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hr.trans (le_max_right _ _)) (by positivity)) (by norm_num)

theorem window_eight :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (1+(b:ℝ)) * (Real.log N)^8 ≤ N →
      rate N b / 81920 ≤ risk N b ∧ risk N b ≤ 524288*rate N b := by
  filter_upwards [uniform_rate (by norm_num : (3:ℝ)<8) (by norm_num : (0:ℝ)<1/4)
    (le_refl _) (by norm_num)] with N h
  intro b hb
  rw [Real.rpow_ofNat] at h
  have he := h b hb
  exact ⟨(le_of_eq (by ring)).trans he.1, he.2⟩

end Risk
end

end TriangleMoments
