import TriangleMoments.Estimator.KernelBase

namespace TriangleMoments

noncomputable section
namespace CutKernel
open Polynomial Polynomial.Chebyshev Real

variable {n : ℕ} {u : ℝ}

private theorem abs_sin_multiple (n : ℕ) (t : ℝ) :
    |Real.sin ((n:ℝ)*t)| ≤ (n:ℝ)*|Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (Real.abs_sin_add_le _ _).trans (add_le_add ih le_rfl)

private theorem half_sin (h : 0 ≤ u) (hh : u ≤ π/2) : u/2 ≤ Real.sin u := by
  have he : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  exact (show u/2 = (1:ℝ)/2*u by ring).trans_le
    ((mul_le_mul_of_nonneg_right he h).trans (Real.mul_le_sin h hh))

private theorem t_orbit (ho : Odd n) (h₁ : -1 ≤ u) (h₂ : u ≤ 1) :
    |(T ℝ (n:ℤ)).eval u| = |Real.sin ((n:ℝ)*Real.arcsin u)| := by
  have hz : Real.cos ((n:ℝ)*(π/2)) = 0 := by
    have he := T_real_cos (π/2) (n:ℤ)
    rw [cos_pi_div_two,Int.cast_natCast,T_eval_zero_of_odd ℝ ((Int.odd_natCast n).2 ho)] at he
    exact he.symm
  have hs : |Real.sin ((n:ℝ)*(π/2))| = 1 := by
    have h := Real.sin_sq_add_cos_sq ((n:ℝ)*(π/2))
    rw [hz,zero_pow (by decide : 2 ≠ 0), add_zero,← sq_abs] at h
    nlinarith [abs_nonneg (Real.sin ((n:ℝ)*(π/2)))]
  have h := T_real_cos (π/2-Real.arcsin u) (n:ℤ)
  rw [Real.cos_pi_div_two_sub,Real.sin_arcsin h₁ h₂,Int.cast_natCast,mul_sub,Real.cos_sub,
    hz,zero_mul,zero_add] at h
  rw [h,abs_mul,hs,one_mul]

private theorem K_formula (ho : Odd n) (h₁ : -1 ≤ u) (h₂ : u ≤ 1) (hu : u ≠ 0) :
    (K n).eval u = (|Real.sin ((n:ℝ)*Real.arcsin u)| / |u|)^4 := by
  let p := T ℝ (n:ℤ)
  have hp : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact T_eval_zero_of_odd ℝ ((Int.odd_natCast n).2 ho)
  have he : p.divX.eval u * u = p.eval u := by
    have h := congrArg (Polynomial.eval u) (divX_mul_X_add p)
    simpa only [hp,eval_add,eval_mul,eval_X,eval_C,add_zero] using h
  rw [K,eval_pow,← t_orbit ho h₁ h₂]
  change (p.divX.eval u)^4 = (|p.eval u| / |u|)^4
  rw [← he,abs_mul,mul_div_cancel_right₀ _ (abs_ne_zero.mpr hu),Even.pow_abs (by decide : Even 4)]

theorem K_symm (ho : Odd n) (hu : 0 ≤ u) (ht : u ≤ 1) :
    (K n).eval (-u) = (K n).eval u := by
  by_cases hz : u = 0
  · rw [hz,neg_zero]
  rw [K_formula ho (by linarith) (by linarith) (neg_ne_zero.mpr hz),
      K_formula ho (by linarith) ht hz,Real.arcsin_neg,mul_neg,Real.sin_neg,abs_neg,abs_neg]

theorem K_upper (ho : Odd n) (hu : 0 < u) (ht : u ≤ 1) :
    (K n).eval u ≤ (n:ℝ)^4 ∧ (K n).eval u ≤ (1/u)^4 := by
  rw [K_formula ho (by linarith) ht hu.ne', abs_of_pos hu]
  have h := abs_sin_multiple n (Real.arcsin u)
  rw [Real.sin_arcsin (by linarith) ht,abs_of_pos hu] at h
  constructor
  · exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hu).mpr h) _
  · exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu.le) _

theorem K_lower (ho : Odd n) (hu : 0 < u) (ht : u ≤ 1) (hb : (n:ℝ)*u ≤ 1/2) :
    ((n:ℝ)/2)^4 ≤ (K n).eval u := by
  have ha := Real.arcsin_nonneg.mpr hu.le
  have h₁ := half_sin ha (Real.arcsin_le_pi_div_two _)
  have h₂ := Real.sin_le ha
  rw [Real.sin_arcsin (by linarith) ht] at h₁ h₂
  have hp : (n:ℝ)*Real.arcsin u ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n),hb,Real.pi_gt_three]
  have hl := half_sin (by positivity) hp
  rw [K_formula ho (by linarith) ht hu.ne', abs_of_pos hu]
  refine pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hu).mpr ?_) _
  apply le_trans _ (le_abs_self _)
  linarith only [hl,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n)]

end CutKernel
end

end TriangleMoments
