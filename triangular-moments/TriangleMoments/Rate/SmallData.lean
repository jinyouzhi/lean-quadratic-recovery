import TriangleMoments.Rate.ScaleChoice

namespace TriangleMoments

/-! Summing every moment and every lag still leaves an exponentially
small total discrepancy. The moment grid is prescribed independently. -/
noncomputable section
namespace Risk
open Real Filter Finset
variable {N L b : ℕ} {α β x : ℝ}

theorem tail_le (L : ℕ) : (3/4:ℝ)^(L/4) ≤ 2*(9/32:ℝ)^(L/18) := by
  have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
    (by omega : 9*(L/18) ≤ 2*(L/4)+1)
  rw [pow_succ, mul_comm 2, pow_mul, pow_mul] at h
  have ht := h.trans (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (3/4:ℝ)^9 ≤ (9/32:ℝ)^2) _)
  rw [← pow_mul (9/32:ℝ) 2, mul_comm 2, pow_mul] at ht
  nlinarith only [ht, show 0 ≤ (9/32:ℝ)^(L/18) by positivity,
    sq_nonneg ((9/32:ℝ)^(L/18))]

theorem raw_total (hN : 1 ≤ N) (hLN : L ≤ N) (hx : 0 ≤ x) (hx' : x ≤ (N:ℝ)^3) :
    4*(8*N*(((L/4:ℕ):ℝ)+1)*x^2*(9/32:ℝ)^(L/18)+8*N*(3/4:ℝ)^(L/4))
      ≤ 128*(N:ℝ)^8*(9/32:ℝ)^(L/18) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : ((L/4:ℕ):ℝ)+1 ≤ 2*N := by exact_mod_cast (show L/4+1 ≤ 2*N by omega)
  have hn : (N:ℝ) ≤ (N:ℝ)^8 := le_self_pow₀ h1 (by decide)
  calc
    _ ≤ 4*(8*N*(2*(N:ℝ))*((N:ℝ)^3)^2*(9/32:ℝ)^(L/18)
         +8*(N:ℝ)^8*(2*(9/32:ℝ)^(L/18))) := by
      have he := tail_le L
      gcongr
    _ = _ := by ring

/-- A denominator of ten in the exponential rate. The finite order and
geometric tail estimates use the same exponential base up to a factor two. -/
theorem packet_rate (hN : 1 ≤ N) (hL : 1048576 ≤ L) (hroom : Real.log N ≤ (L:ℝ)/65536) :
    128*(N:ℝ)^8*(9/32:ℝ)^(L/18) ≤ (2:ℝ)^(-((L:ℝ)/10)) := by
  have hn : 0 < (N:ℝ) := by positivity
  have hl : (1048576:ℝ) ≤ L := by exact_mod_cast hL
  have hr : (L:ℝ) < 18*((L/18:ℕ):ℝ)+18 :=
    by exact_mod_cast (show L < 18*(L/18)+18 by omega)
  have hq : 11*Real.log (9/32) ≤ -(20*Real.log 2) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<(9/32)^11)
      (by norm_num : (9/32:ℝ)^11 ≤ ((2:ℝ)^20)⁻¹)
    rw [Real.log_inv, Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    exact hh
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_rpow (by norm_num)]
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)
  have hg := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (L/18))
  have he := mul_lt_mul_of_pos_right hr (Real.log_pos (by norm_num : (1:ℝ)<2))
  have hd := mul_le_mul_of_nonneg_left Windows.lo_log2 (Nat.cast_nonneg (α:=ℝ) L)
  have hu := Windows.hi_log2
  push_cast
  linarith only [hc,hg,he,hu,hd,hl,hroom]

theorem total_rate (hN : 1 ≤ N) (hL : 1048576 ≤ L) (hroom : Real.log N ≤ (L:ℝ)/65536) :
    128*(N:ℝ)^8*(9/32:ℝ)^(L/18) ≤ (2:ℝ)^(-((L:ℝ)/1024)) := by
  apply (packet_rate hN hL hroom).trans
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) L])

theorem bit_room (ha : β < α) :
    ∀ᶠ N : ℕ in atTop, ∀ L b : ℕ, (N:ℝ)^α ≤ L → (b:ℝ) ≤ (N:ℝ)^β →
      (2:ℝ)^(-((L:ℝ)/1024)) < (1/2:ℝ)^b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((tendsto_rpow_atTop (sub_pos.mpr ha)).eventually
    (eventually_gt_atTop 1024)),eventually_ge_atTop (1:ℕ)] with N hpow hN
  intro L b hL hb
  change 1024 < (N:ℝ)^(α-β) at hpow
  have hn : (0:ℝ) < N := by positivity
  have hbb : 1024*(b:ℝ) < L := by
    rw [Real.rpow_sub hn] at hpow
    linarith only [hb,(lt_div_iff₀ (by positivity)).mp hpow,hL]
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

end Risk
end

end TriangleMoments
