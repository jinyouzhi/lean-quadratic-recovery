import TriangleMoments.High.Mesh

/-!
The oriented cardinal factors increase before the grid centre and decrease
after it. Both statements hold coefficientwise in the negative variable.
Only the right-hand comparison is needed in addition to CutOrder.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

namespace Step
variable {N k t r : ℕ}

theorem Alt.eval_nonneg {p : ℝ[X]} (hp : Alt p) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ p.eval (-a) := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply sum_nonneg
  intro i _
  rw [neg_eq_neg_one_mul a, mul_pow, ← mul_assoc, mul_comm (p.coeff i)]
  exact mul_nonneg (hp i) (pow_nonneg ha i)

private lemma left_step (N k t : ℕ) :
    left N k (t+1) = left N k t * (C ((t:ℝ)+1)⁻¹ * factor N k t) := by
  simp only [left,denom,prod_range_succ]
  ring

private lemma right_step (N k t r : ℕ) :
    right N k t (r+1) =
      right N k (t+1) r * (C ((r:ℝ)+1)⁻¹ * factor N k (t+1)) := by
  rw [right,denom,prod_range_succ,prod_range_succ',right,denom]
  simp only [show ∀ j : ℕ, t + (j+1+1) = t+1+(j+1) by intro; omega]
  ring

private lemma factor_gap_down (h : r ≤ t) (N k : ℕ) :
    Alt (C ((r:ℝ)+1)⁻¹ * factor N k (t+1) -
      C ((t:ℝ)+1)⁻¹ * factor N k t) := by
  have hr : (r:ℝ) ≤ t := by exact_mod_cast h
  have hi : ((t:ℝ)+1)⁻¹ ≤ ((r:ℝ)+1)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₀ : ((t:ℝ)+1)⁻¹ * (offset k + t) ≤
      ((r:ℝ)+1)⁻¹ * (offset k + ((t+1:ℕ):ℝ)) :=
    mul_le_mul hi (by push_cast; linarith) (by unfold offset; positivity) (by positivity)
  have h₁ : ((t:ℝ)+1)⁻¹ * N ≤ ((r:ℝ)+1)⁻¹ * N :=
    mul_le_mul_of_nonneg_right hi (by positivity)
  have hc := Alt.linear (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)
  convert hc using 1
  simp only [factor,map_sub,map_mul]
  ring

theorem alt_gap_down (hl : N-k ≤ 2*t+2) (hu : t+1 < N-k) :
    Alt (oriented N k t - oriented N k (t+1)) := by
  let r := order N k - (t+1)
  have ht : r ≤ t := by unfold r order; omega
  have he : order N k - t = r+1 := by unfold r order; omega
  rw [oriented,oriented,he,left_step,right_step]
  have hp := ((alt_left N k t).mul (alt_right N k (t+1) r)).mul (factor_gap_down ht N k)
  convert hp using 1
  unfold r
  ring

end Step

namespace EdgeWeights
variable {n t : ℕ}

def weight (n N t : ℕ) : ℝ :=
  (Step.oriented n 0 t).eval (-((n:ℝ)⁻¹*N))

theorem nonneg (n N t : ℕ) : 0 ≤ weight n N t :=
  (Step.alt_oriented n 0 t).eval_nonneg (by positivity)

theorem left_mono (N : ℕ) (ht : t+1 < n/2) :
    weight n N t ≤ weight n N (t+1) := by
  have h := (Step.alt_gap (N:=n) (k:=0) (t:=t) (by omega)).eval_nonneg
    (by positivity : 0 ≤ (n:ℝ)⁻¹*N)
  rwa [eval_sub, sub_nonneg] at h

theorem right_anti (N : ℕ) (ht : n/2 ≤ t) (hu : t+1 < n) :
    weight n N (t+1) ≤ weight n N t := by
  have h := (Step.alt_gap_down (N:=n) (k:=0) (t:=t) (by omega) (by omega)).eval_nonneg
    (by positivity : 0 ≤ (n:ℝ)⁻¹*N)
  rwa [eval_sub, sub_nonneg] at h

theorem signed {n : ℕ} (hn : 1 ≤ n) (N t : ℕ) :
    (cardinalStep (n-1) t).eval (-(N:ℝ)) = (-1:ℝ)^t * weight n N t := by
  rw [cardinalStep, eval_comp, Step.basis_eq, eval_mul, eval_C, eval_mul, eval_C, eval_X,
    Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, mul_neg, weight]

end EdgeWeights
end TriangleMoments.LagInterpolation
end
