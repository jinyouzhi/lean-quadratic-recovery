import Mathlib

/-! A logarithmic number of extra orders at logarithmically many lags
suffices for strict separation at an explicit precision. -/
namespace TriangleMoments.LagInterpolation

def logPad (N : ℕ) : ℕ := 2 * Nat.log 2 N + 58

private lemma width_dyadic (l : ℕ) (hl : 11 ≤ l) : 32*l + 928 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l _ ih =>
    rw [pow_succ]
    omega

theorem logPad_room {N : ℕ} (hN : 2048 ≤ N) : 16*logPad N ≤ N := by
  have hl : 11 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hN)
  rw [logPad, show 16*(2*Nat.log 2 N + 58) = 32*Nat.log 2 N + 928 by ring]
  exact (width_dyadic _ hl).trans (Nat.pow_log_le_self 2 (by omega))

private lemma next_dyadic (N : ℕ) : (N:ℝ) < (2:ℝ)^(Nat.log 2 N + 1) := by
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N

theorem logPad_gain (N : ℕ) :
    65536*Real.sqrt N*(1*(3*(4/5:ℝ)^(logPad N))) < 1 := by
  let l := Nat.log 2 N
  have hn : (N:ℝ) < (2:ℝ)^(l+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 1)
  rw [one_pow,one_mul,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
  have hpow : (4/5:ℝ)^(logPad N*2) ≤ (1/2:ℝ)^l * (4/5:ℝ)^116 := by
    rw [show logPad N*2 = 4*l+116 by unfold logPad l; ring,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have he : (2:ℝ)^l*(1/2:ℝ)^l = 1 := by rw [← mul_pow]; norm_num
  calc
    _ ≤ (65536:ℝ)^2*2^(l+1)*(3^2*((1/2:ℝ)^l*(4/5:ℝ)^116)) := by gcongr
    _ = (65536:ℝ)^2*2*(3^2*(4/5:ℝ)^116) * ((2:ℝ)^l*(1/2:ℝ)^l) := by rw [pow_succ]; ring
    _ < 1 := by rw [he]; norm_num

/-- Use two bits above the dyadic order in each of the N factors of 2N.
The spare bits cover the larger prefactor 8N. -/
theorem bits_suffice {N b : ℕ} (hN : 32 ≤ N) (hb : (N+1)*(Nat.log 2 N + 3) ≤ b) :
    8*N*(1/2:ℝ)^b*(2*(N:ℝ))^N ≤ 1 := by
  let l := Nat.log 2 N
  have hn : (N:ℝ) ≤ (2:ℝ)^(l+1) := (next_dyadic N).le
  have h₂ : 2*(N:ℝ) ≤ (2:ℝ)^(l+2) := by
    rw [show l+2 = (l+1)+1 by omega, pow_succ]
    linarith only [hn]
  have h₈ : 8*(N:ℝ) ≤ (2:ℝ)^(l+4) := by
    rw [show l+4 = (l+1)+3 by omega, pow_add]
    linarith only [hn]
  have hb' : l+4 + (l+2)*N ≤ b := by
    apply le_trans _ hb
    unfold l
    nlinarith
  rw [one_div_pow, ← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_le_one (by positivity)]
  calc
    _ ≤ (2:ℝ)^(l+4) * ((2:ℝ)^(l+2))^N := by gcongr
    _ = (2:ℝ)^(l+4 + (l+2)*N) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb'

end TriangleMoments.LagInterpolation
