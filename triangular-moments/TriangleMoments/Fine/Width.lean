import TriangleMoments.Fine.Bounded

/-! Elementary scale comparisons for every integer budget between zero and N. -/
noncomputable section
namespace TriangleMoments.Fine
open Windows
variable {N b n : ℕ} {B : ℝ}

def transition (N : ℕ) := Real.log (2*(N:ℝ))^2
def ratio (N b : ℕ) := (N:ℝ) / ((1+b:ℝ)*transition N)
def rate (N b : ℕ) := (N:ℝ)*transition N*Real.log (1+ratio N b)

theorem transition_min (hN : 3 ≤ N) : 1/4 ≤ transition N := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hm := lo_log2.trans (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ 2*N by linarith))
  unfold transition
  nlinarith only [hm]

theorem transition_pos (hN : 3 ≤ N) : 0 < transition N :=
  lt_of_lt_of_le (by norm_num) (transition_min hN)

theorem ratio_nonneg (N b : ℕ) : 0 ≤ ratio N b := by unfold ratio transition; positivity

private lemma log_scaled {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    Real.log (1+k*y) ≤ k*Real.log (1+y) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (one_add_mul_le_pow (by linarith : -2 ≤ y) k)

theorem high_width (hN : 3 ≤ N) (hb : b ≤ N) (hn : 1 ≤ n) (hbn : b ≤ 96*n) :
    Real.log (1+(1+32*(N:ℝ)/n)/transition N) ≤ 4100*Real.log (1+ratio N b) := by
  have hB := transition_pos hN
  have hm : 32*(1+(b:ℝ)) ≤ 4096*n := by
    exact_mod_cast (show 32*(1+b) ≤ 4096*n by omega)
  have hv : 32*(N:ℝ)/n ≤ 4096*((N:ℝ)/(1+b:ℝ)) := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) N)]
  have ho : 1 ≤ 2*((N:ℝ)/(1+b:ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (show 1+b ≤ 2*N by omega)
  have hl := log_scaled (ratio_nonneg N b) 4100
  push_cast at hl
  apply le_trans _ hl
  apply Real.log_le_log (by positivity)
  unfold ratio
  rw [div_mul_eq_div_div]
  apply add_le_add_right
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hv,ho]) hB.le

private lemma low_budget (hN : 3 ≤ N)
    (h : ¬ (64 ≤ b ∧ 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2)) :
    (1+(b:ℝ))^2 * transition N ≤ 512^2*(N:ℝ) := by
  let t := Real.sqrt (Real.sqrt (N:ℝ))
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hp : 0 < t := by linarith
  have ht4 : (t^2)^2 = N := by
    unfold t
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hl : Real.log N ≤ 4*(t-1) := by
    have hs := Real.log_le_sub_one_of_pos hp
    unfold t at hs
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)] at hs
    linarith only [hs]
  have hv : 1+(b:ℝ) ≤ 112*t := by
    by_cases h' : 64 ≤ b
    · have he := lt_of_not_ge fun he => h ⟨h',he⟩
      linarith only [ht,hl,he,mul_le_mul_of_nonneg_left lo_log2 (Nat.cast_nonneg (α:=ℝ) b)]
    have hb : (b:ℝ) ≤ 63 := by exact_mod_cast (show b ≤ 63 by omega)
    linarith
  have hu : Real.log (2*N) ≤ 4*t := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [hi_log2,hl]
  have hu' : 0 ≤ Real.log (2*N) := Real.log_nonneg (by linarith)
  unfold transition
  rw [← mul_pow, show (512:ℝ)^2*N = (512*t^2)^2 by rw [mul_pow, ht4]]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul hv hu hu' (by positivity)).trans
  nlinarith only [sq_nonneg t]

theorem low_width (hN : 3 ≤ N)
    (h : ¬ (64 ≤ b ∧ 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2)) :
    Real.log (1+(N:ℝ)/transition N) ≤ 4100*Real.log (1+ratio N b) := by
  have hB := transition_pos hN
  have hm := low_budget hN h
  have hx := ratio_nonneg N b
  have hr : (N:ℝ)/transition N ≤ (512*ratio N b)^2 := by
    unfold ratio
    field_simp
    linarith only [hm]
  have hl := log_scaled hx 512
  push_cast at hl
  have hu : 1+(N:ℝ)/transition N ≤ (1+512*ratio N b)^2 := by
    linarith only [hr,hx]
  have hs := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hs
  push_cast at hs
  linarith only [hs,hl,Real.log_nonneg (le_add_of_nonneg_right hx : 1 ≤ 1+ratio N b)]

private lemma prod_ratio (hN : 3 ≤ N) (b : ℕ) :
    (N:ℝ)*transition N*ratio N b = (N:ℝ)^2/(1+b:ℝ) := by
  have hB := transition_pos hN
  unfold ratio
  field_simp

/-- The refined scale is always bounded by the Lipschitz scale. -/
theorem rate_upper (hN : 3 ≤ N) (b : ℕ) : rate N b ≤ (N:ℝ)^2/(1+b:ℝ) := by
  have hB := transition_pos hN
  have hx := ratio_nonneg N b
  have hu : Real.log (1+ratio N b) ≤ ratio N b := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+ratio N b by positivity)]
  rw [← prod_ratio hN]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- Above the transition it agrees with the Lipschitz scale up to a factor two. -/
theorem rate_above (hN : 3 ≤ N) (hx : ratio N b ≤ 1) :
    (N:ℝ)^2/(1+b:ℝ) ≤ 2*rate N b := by
  have hB := transition_pos hN
  rw [← prod_ratio hN, rate]
  linarith only [mul_le_mul_of_nonneg_left (small_log (ratio_nonneg N b) hx)
    (by positivity : 0 ≤ (N:ℝ)*transition N)]

theorem rate_min (hN : 3 ≤ N) (hb : b ≤ N) : 1 ≤ 4*rate N b := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  by_cases hx : ratio N b ≤ 1
  · have hr : 1 ≤ (N:ℝ)^2/(1+b:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hn, show (b:ℝ) ≤ N by exact_mod_cast hb]
    linarith only [hr,rate_above hN hx]
  have hl := lo_log2.trans (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show 2 ≤ 1+ratio N b by linarith))
  have hu : 3*(1/4:ℝ)*(1/2) ≤ rate N b := by
    unfold rate
    have hB := transition_pos hN
    exact mul_le_mul (mul_le_mul hn (transition_min hN) (by norm_num) (by positivity))
      hl (by norm_num) (by positivity)
  linarith only [hu]

end TriangleMoments.Fine
end
