import TriangleMoments.Rate.ScaleParams

namespace TriangleMoments

/-! Deterministic choice of all parameters for the carrier construction. -/
noncomputable section
namespace Risk
open Real Filter Finset
variable {N L K : ℕ} {α β c x : ℝ}

theorem loss_one {x : ℝ} (h1 : 2 ≤ x) :
    16*x^4*2*Real.exp (-(20*Real.log x))*x^8 < 1 := by
  have h0 : 0 < x := by linarith
  have he : Real.exp (-(20*Real.log x)) ≤ (x^20)⁻¹ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
      Real.log_inv,Real.log_pow]
    norm_num
  calc
    _ ≤ 16*x^4*2*(x^20)⁻¹*x^8 := by gcongr
    _ = 32/x^8 := by field_simp; ring
    _ < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) h1 8]

theorem small_loss (h1 : 2 ≤ x) (hl : 20 ≤ Real.log x) (hc : 1 ≤ c*x) :
    16*x^4*2*Real.exp (-(20*Real.log x))*x^8 < c*x*Real.log x^3 := by
  exact (loss_one h1).trans_le (one_le_mul_of_one_le_of_one_le hc
    (one_le_pow₀ (by linarith)))

structure Setup (N L K : ℕ) (α : ℝ) : Prop where
  big : 256 ≤ N
  start : 1048576 ≤ L
  left : (N:ℝ)^α ≤ L
  stop : L ≤ K
  freq : 4*K ≤ N
  root : (N:ℝ) ≤ (L:ℝ)^2
  logpow : (Real.log N)^4 ≤ (L:ℝ)
  room : Real.log N ≤ (L:ℝ)/65536
  cap : (K:ℝ)*(4*(Real.log N)^3) ≤ (N:ℝ)
  diag : 2 * (gain α * N * Real.log N ^ 3) ≤
      4/10*(N:ℝ)*(Real.log N / 32)^2 * (∑ j ∈ Icc L K,(j:ℝ)⁻¹)
  prob : 16*(N:ℝ)^4*2*Real.exp (-(20*Real.log N))*(N:ℝ)^8 < gain α * N * Real.log N ^ 3

theorem Setup.eight (h : Setup N L K α) : 8*K ≤ N := by
  have hn : (2:ℝ)^4 ≤ N := by exact_mod_cast (show 2^4 ≤ N by have := h.big; omega)
  have hl := Real.log_le_log (by norm_num) hn
  rw [Real.log_pow] at hl
  have h2 : 2 ≤ Real.log N := by norm_num at hl; linarith [Windows.lo_log2]
  have hh : (8:ℝ) ≤ 4*(Real.log N)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h2 3]
  have hb := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) K)).trans h.cap
  rw [mul_comm] at hb
  exact_mod_cast hb

theorem parameters (ha : 1/2 ≤ α) (ha' : α < 1) :
    ∀ᶠ N : ℕ in atTop, Setup N (leftEdge α N) (rightEdge N) α := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hα : 0 < α := by linarith
  have hγ : 0 < (1-α)/4 := by linarith
  have hp := gain_pos ha'
  filter_upwards [eventually_ge_atTop (256:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20),
    ht.eventually (eventually_ge_atTop (1/gain α)),
    ht.eventually ((tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 1048576)),
    ht.eventually ((tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop 2)),
    ht.eventually (logpow_bound hγ),
    ht.eventually ((isLittleO_log_rpow_atTop hα).bound (show (0:ℝ) < 1/65536 by norm_num))]
    with N hN hl hc hs hr hpow hcut
  have hn : (256:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by linarith
  have h1 : (1:ℝ) < N := by linarith
  change 20 ≤ Real.log N at hl
  change 1048576 ≤ (N:ℝ)^α at hs
  change 1/gain α ≤ (N:ℝ) at hc
  change (Real.log N)^4 ≤ (N:ℝ)^((1-α)/4) at hpow
  have hll : 0 < Real.log N := by linarith
  let L := leftEdge α N
  let K := rightEdge N
  have hL : (N:ℝ)^α ≤ L := Nat.le_ceil _
  have hL' : (L:ℝ) < (N:ℝ)^α+1 := Nat.ceil_lt_add_one (by positivity)
  have hK : (N:ℝ)/(4*(Real.log N)^3) < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hbig : 1048576 ≤ L := by exact_mod_cast hs.trans hL
  have hcap : (K:ℝ)*(4*(Real.log N)^3) ≤ N :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hpow' : 4*(Real.log N)^3 ≤ (N:ℝ)^((1-α)/4) := by
    apply le_trans _ hpow
    rw [pow_succ (Real.log N) 3, mul_comm _ (Real.log N)]
    gcongr
    linarith
  obtain ⟨hLK,hdiag⟩ := mass_gain h1 ha' (by omega : 1 ≤ L)
    (log_separation ha h1 hL hL' hK hpow' hr)
  refine ⟨hN,hbig,hL,hLK,?_,?_,?_,?_,hcap,hdiag,small_loss (by linarith) hl ?_⟩
  · have hq : 4 ≤ 4*Real.log N^3 :=
      by linarith only [pow_le_pow_left₀ (by norm_num) hl 3]
    have hk := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) K)
    rw [mul_comm _ (4:ℝ)] at hk
    exact_mod_cast hk.trans hcap
  · calc
      (N:ℝ) = ((N:ℝ)^((1:ℝ)/2))^2 := by
        rw [← Real.rpow_mul_natCast] <;> try positivity
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le h1.le ha).trans hL) _
  · exact hpow.trans ((Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)).trans hL)
  · change ‖Real.log N‖ ≤ 1/65536 * ‖(N:ℝ)^α‖ at hcut
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hll,abs_of_nonneg (by positivity)] at hcut
    linarith only [hcut,hL]
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp hc

end Risk
end

end TriangleMoments
