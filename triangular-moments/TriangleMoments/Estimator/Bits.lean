import Mathlib

namespace TriangleMoments

namespace CutKernel
open Real

/-- Round b/32 down to an odd index. The elementary inequality 3 ≤ 2²
    already leaves enough room for the cost of all lags and coefficients. -/
theorem bit_choice {N b : ℕ} (hN : 3 ≤ N) (hb : 64 ≤ b)
    (hlog : 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2) :
    ∃ n : ℕ, 1 ≤ n ∧ Odd n ∧ b ≤ 96*n ∧
      (N:ℝ)^2*(1/2:ℝ)^b*(32*3^(8*n)) ≤ 1 := by
  let n := 2*((b-32)/64)+1
  have hn : 32*n ≤ b := by unfold n; omega
  refine ⟨n, by unfold n; omega, ⟨(b-32)/64,rfl⟩, by unfold n; omega, ?_⟩
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₃ : Real.log 3 ≤ 2*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h₅ : Real.log 32 = 5*Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  have hc : 15 + 48*(n:ℝ) ≤ 2*b := by
    exact_mod_cast (show 15 + 48*n ≤ 2*b by omega)
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by norm_num) (by norm_num),Real.log_one,h₅]
  push_cast
  linarith only [hlog,mul_le_mul_of_nonneg_right hc h₂,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) n)]

/-- Transfer the logarithmic width estimate for the kernel to the bit budget. -/
theorem log_control {N b n : ℕ} (hN : 3 ≤ N) (hn : 1 ≤ n) (hbn : b ≤ 96*n) :
    2 + Real.log (2 + 32*(N:ℝ)/n) ≤
      16*(1+Real.log (1+(N:ℝ)/(1+b:ℝ))) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ (N:ℝ)/(1+b:ℝ) := div_nonneg hN'.le (by positivity)
  have hm : 32*(1+(b:ℝ)) ≤ 4096*n := by
    exact_mod_cast (show 32*(1+b) ≤ 4096*n by omega)
  have he : 32*(N:ℝ)/n ≤ 4096*((N:ℝ)/(1+b:ℝ)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm hN'.le]
  have hz : 2 + 32*(N:ℝ)/n ≤ 2^12*(1+(N:ℝ)/(1+b:ℝ)) := by
    linarith only [he]
  have h := Real.log_le_log (by positivity) hz
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 1+(N:ℝ)/(1+b:ℝ) by linarith only [hx])
  push_cast at h
  linarith only [h,h₂,hl]

end CutKernel

end TriangleMoments
