import TriangleMoments.Rate.MovingBand
import TriangleMoments.Fine.Width

/-! Comparing the length of a geometric packet family to the logarithmic
factor in the fine risk. -/
noncomputable section
namespace TriangleMoments.Packet
open Risk Finset

variable {N b k : ℕ}

/-- The first usable frequency now needs only ten units per bit. -/
def packetFloor (N b : ℕ) := max (leftEdge (1/2) N) (10*(1+b))

theorem width_comparison (hn : 1 < (N:ℝ)) (hl : 20 ≤ Real.log N) :
    Real.log N ^ 2 ≤ Fine.transition N ∧ Fine.transition N ≤ 4*Real.log N ^ 2 := by
  have hp : 0 < (N:ℝ) := by linarith
  have hpos : 0 ≤ Real.log N := by linarith
  unfold Fine.transition
  rw [Real.log_mul (by norm_num) hp.ne']
  constructor
  · gcongr
    linarith only [Windows.lo_log2]
  calc
    _ ≤ (2*Real.log N)^2 := by
      apply pow_le_pow_left₀ (by linarith [Windows.lo_log2])
      linarith [Windows.hi_log2]
    _ = _ := by ring

theorem log_root_width (hn : 1 < (N:ℝ)) (hl : 20 ≤ Real.log N)
    (hp : Real.log N ^ 4 ≤ (N:ℝ)^((1:ℝ)/8)) :
    Real.log ((leftEdge (1/2) N:ℝ) * Real.log N ^ 2) ≤ 3/4*Real.log N := by
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < Real.log N := by linarith
  have hL : (N:ℝ)^((1:ℝ)/2) ≤ leftEdge (1/2) N := Nat.le_ceil _
  have hU : (leftEdge (1/2) N:ℝ) < (N:ℝ)^((1:ℝ)/2)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht := Real.one_le_rpow hn.le (show (0:ℝ) ≤ 1/2 by norm_num)
  have hLp : 0 < (leftEdge (1/2) N:ℝ) := by linarith
  have hu := Real.log_le_log hLp
    (show (leftEdge (1/2) N:ℝ) ≤ 2*(N:ℝ)^((1:ℝ)/2) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow h0] at hu
  have hh := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_rpow h0] at hh
  rw [Real.log_mul hLp.ne' (by positivity), Real.log_pow]
  push_cast at hh ⊢
  linarith only [hu, hh, Windows.hi_log2, hl]

theorem root_width (hn : 1 < (N:ℝ)) (hl : 20 ≤ Real.log N)
    (hp : Real.log N ^ 4 ≤ (N:ℝ)^((1:ℝ)/8)) :
    (leftEdge (1/2) N:ℝ) * Real.log N ^ 2 ≤ N := by
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < Real.log N := by linarith
  have hL : (N:ℝ)^((1:ℝ)/2) ≤ leftEdge (1/2) N := Nat.le_ceil _
  have hLp : 0 < (leftEdge (1/2) N:ℝ) := lt_of_lt_of_le (by positivity) hL
  rw [← Real.log_le_log_iff (by positivity) h0]
  exact (log_root_width hn hl hp).trans (by linarith)

theorem logarithmic_width (hn : 1 < (N:ℝ)) (hl : 20 ≤ Real.log N)
    (hp : Real.log N ^ 4 ≤ (N:ℝ)^((1:ℝ)/8)) (hk : 1 ≤ k)
    (hstop : (N:ℝ) < 4^k * ((packetFloor N b:ℝ) * Real.log N ^ 2)) :
    Real.log (1+Fine.ratio N b) ≤ 20*(k:ℝ) := by
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 0 < Real.log N := by linarith
  have h2 := (width_comparison hn hl).1
  have h3 : 1 ≤ Fine.transition N := by nlinarith only [hl, h2]
  have h4 : 0 < Fine.transition N := by linarith
  have hr := Fine.ratio_nonneg N b
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Windows.hi_log2]
  have hpow := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k)
  rcases le_total (leftEdge (1/2) N) (10*(1+b)) with h|h
  · rw [packetFloor, max_eq_right h] at hstop
    push_cast at hstop
    have hv : Fine.ratio N b ≤ 10*(4:ℝ)^k := by
      rw [Fine.ratio, div_le_iff₀ (by positivity)]
      calc
        _ ≤ 4^k * (10*(1+(b:ℝ)) * Real.log N ^ 2) := hstop.le
        _ ≤ 4^k * (10*(1+(b:ℝ)) * Fine.transition N) := by gcongr
        _ = _ := by ring
    have hx := Real.log_le_log (by positivity : 0 < 1+Fine.ratio N b)
      (show 1+Fine.ratio N b ≤ 2048*(4:ℝ)^k by
        linarith only [hv, one_le_pow₀ (show (1:ℝ)≤4 by norm_num) (n:=k)])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (2048:ℝ) = 2^11 by norm_num, Real.log_pow] at hx
    push_cast at hx
    linarith only [hx,hpow,hk',Windows.hi_log2]
  rw [packetFloor, max_eq_left h] at hstop
  have hL : (N:ℝ)^((1:ℝ)/2) ≤ leftEdge (1/2) N := Nat.le_ceil _
  have hLp : 0 < (leftEdge (1/2) N:ℝ) := lt_of_lt_of_le (by positivity) hL
  have hm := Real.log_le_log h0 hstop.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hm
  have hu : Fine.ratio N b ≤ N :=
    div_le_self h0.le (one_le_mul_of_one_le_of_one_le (by simp) h3)
  have hx := Real.log_le_log (by positivity : 0 < 1+Fine.ratio N b)
    (show 1+Fine.ratio N b ≤ 2*N by linarith)
  rw [Real.log_mul (by norm_num) h0.ne'] at hx
  linarith only [hx,hm,log_root_width hn hl hp,hpow,Windows.hi_log2,hk']

end TriangleMoments.Packet
end
