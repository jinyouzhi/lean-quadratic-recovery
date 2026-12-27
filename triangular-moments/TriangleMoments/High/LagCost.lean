import TriangleMoments.High.LagDecode

/-! Explicit total amplification for the lag-dependent interpolation rule. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments FixedGrid

/-- Sum of the per-lag coefficient bounds. The powers of two contribute a
geometric sum instead of a factor N times the largest power. -/
theorem total_cost (N : ℕ) :
    (∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k)) ≤
      (N.centralBinom:ℝ) * (2^N-1) := by
  have hsum : (∑ k ∈ range N, (2:ℝ)^(order N k)) = 2^N-1 := by
    have hr := sum_range_reflect (fun j => (2:ℝ)^j) N
    simp only [show ∀ k, order N k = N-1-k by intro k; unfold order; omega]
    rw [hr, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    norm_num
  rw [← hsum, mul_sum]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_centralBinom (order N k) N) (by positivity)

/-- Central binomial bound with an elementary inductive proof, valid at zero. -/
theorem central_square (N : ℕ) :
    (3*(N:ℝ)+1)*(N.centralBinom:ℝ)^2 ≤ ((4:ℝ)^N)^2 := by
  induction N with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have he : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hp : (3*((n:ℝ)+1)+1)*(2*(2*(n:ℝ)+1))^2 ≤
        16*((n:ℝ)+1)^2*(3*(n:ℝ)+1) := by
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    rw [Nat.cast_succ, pow_succ (4:ℝ)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mp
    calc
      _ = (3*((n:ℝ)+1)+1)*(((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2 := by ring
      _ = (3*((n:ℝ)+1)+1)*(2*(2*(n:ℝ)+1))^2*(n.centralBinom:ℝ)^2 := by
        rw [he, mul_pow, mul_assoc]
      _ ≤ 16*((n:ℝ)+1)^2*(3*(n:ℝ)+1)*(n.centralBinom:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16*((n:ℝ)+1)^2)]

theorem central_scaled (N : ℕ) :
    (N:ℝ)*N.centralBinom ≤ Real.sqrt ((N:ℝ)/3)*4^N := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (central_square N) (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (N.centralBinom:ℝ))]

variable {N : ℕ} {q B : ℝ} {f : ℕ → ℕ → ℝ}

/-- An explicit finite-size upper bound for every bounded real quadratic statistic. -/
theorem rule_binomial (hq : 0 < q) (hB : 0 ≤ B)
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) (a : Signal) :
    |rule N q f (record N q a) - quadratic N f a| ≤
      (N:ℝ)*q*B*N.centralBinom*(2^N-1) := by
  exact (rule_error hq hf a).trans
    ((mul_le_mul_of_nonneg_left (total_cost N) (by positivity)).trans_eq (by ring))

theorem rule_bound (hq : 0 < q) (hB : 0 ≤ B)
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) (a : Signal) :
    |rule N q f (record N q a) - quadratic N f a| ≤
      Real.sqrt ((N:ℝ)/3)*q*B*2^(3*N) := by
  apply (rule_binomial hq hB hf a).trans
  calc
    _ ≤ (N:ℝ)*q*B*N.centralBinom*2^N :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
    _ = (N:ℝ)*N.centralBinom*(q*B*2^N) := by ring
    _ ≤ Real.sqrt ((N:ℝ)/3)*4^N*(q*B*2^N) :=
      mul_le_mul_of_nonneg_right (central_scaled N) (by positivity)
    _ = _ := by
      rw [pow_mul, show (2:ℝ)^3=4*2 by norm_num, mul_pow (4:ℝ) 2]
      ring

end TriangleMoments.LagInterpolation
end
