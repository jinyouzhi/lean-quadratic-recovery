import TriangleMoments.Tools.Convolution

/-! Pointwise control at short scales. The exact convolution identity at
averaging length one gives a Lipschitz bound uniform in the position of the cut. -/
noncomputable section
namespace TriangleMoments.Windows
open Finset
variable {a : Seq} {N : ℕ}

private lemma window_abs (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1) (h x : ℕ) :
    |D a N h x| ≤ h := by
  rw [← tile_D]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range h, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact ha _ (by assumption)
      · norm_num
    _ = _ := by simp

/-- The one-step variation of the triangular sum is at most N+1. -/
theorem bounded_shift (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1) (h t : ℕ) :
    |S a N t - S a N (t-h)| ≤ ((N:ℝ)+1)*h := by
  have he := convolution a N 1 h t
  simp only [smooth, range_one, sum_singleton, Nat.sub_zero, Nat.cast_one, div_one] at he
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ Icc 1 (N+1), (h:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      have hx := window_abs ha 1 x
      rw [Nat.cast_one] at hx
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (window_abs ha _ _)
    _ = _ := by simp [Nat.card_Icc]

private lemma smoothing_error (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    |S a N t - smooth a N d t| ≤ ((N:ℝ)+1)*d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : S a N t - smooth a N d t =
      (∑ j ∈ range d, (S a N t - S a N (t-j))) / d := by
    rw [smooth, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range d, ((N:ℝ)+1)*d := by
      refine sum_le_sum fun j hj => (bounded_shift ha j t).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hj).le) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

variable {B C : ℝ}

/-- At small displacements, t is comparable to log(1+t). -/
theorem small_log {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ≤ 2*Real.log (1+x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1+x by positivity)
  have h' : x/2 ≤ 1-(1+x)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]
  linarith only [h,h']

private lemma step_log {x : ℝ} (hx : 1 ≤ 2*x) :
    1 ≤ 4*(Real.log (1+2*x) - Real.log (1+x)) := by
  have h0 : 0 < x := by linarith
  rw [← Real.log_div (by positivity) (by positivity)]
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < (1+2*x)/(1+x) by positivity)
  rw [inv_div] at h
  have h' : (1+x)/(1+2*x) ≤ 3/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [h,h']

private lemma small_bound (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ B) :
    ((N:ℝ)+1)*x ≤ 2*C*Real.log (1+x/B) := by
  have ht := small_log (div_nonneg hx hB.le) ((div_le_one hB).mpr hu)
  have hc : 0 ≤ C := le_trans (by positivity) hC
  calc
    _ = ((N:ℝ)+1)*B*(x/B) := by field_simp
    _ ≤ C*(2*Real.log (1+x/B)) := by gcongr
    _ = _ := by ring

private lemma double_step (he : EnergyControl N a C) {d : ℕ}
    (hd : 1 ≤ d) (hu : d ≤ N) (t : ℕ) :
    |smooth a N d t - smooth a N (2*d) t| ≤ C := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have eq : 2*smooth a N (2*d) t = smooth a N d t + smooth a N d (t-d) := by
    rw [smooth, smooth, smooth, two_mul d, sum_range_add, Nat.cast_add]
    simp_rw [Nat.sub_add_eq]
    field_simp
    ring
  have h := abs_le.mp (smooth_shift he hd hu hd hu (by omega) t)
  rw [abs_le]
  constructor <;> linarith only [h,eq,he.nonneg]

private lemma bounded_telescope (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    (he : EnergyControl N a C) (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    (t j : ℕ) (hj : 2^j ≤ N) :
    |S a N t - smooth a N (2^j) t| ≤ 4*C*Real.log (1+(2:ℝ)^j/B) := by
  have hc := he.nonneg
  induction j with
  | zero =>
    simp only [pow_zero, smooth, range_one, sum_singleton, Nat.sub_zero, Nat.cast_one,
      div_one, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  | succ j ih =>
    rw [pow_succ'] at hj
    rw [pow_succ', pow_succ', mul_div_assoc]
    have hd : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    have hu : 2^j ≤ N := by omega
    by_cases hb : 2*(2:ℝ)^j ≤ B
    · have hs := smoothing_error ha (show 1 ≤ 2*2^j by omega) t
      push_cast at hs
      refine (hs.trans (small_bound hB hC (by positivity) hb)).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hs : 1 ≤ 2*((2:ℝ)^j/B) := by
      rw [← mul_div_assoc, le_div_iff₀ hB]
      linarith
    apply (abs_sub_le _ (smooth a N (2^j) t) _).trans
    apply (add_le_add (ih hu) (double_step he hd hu t)).trans
    linarith only [mul_le_mul_of_nonneg_left (step_log hs) hc]

/-- A uniform modulus with a movable transition scale B. It interpolates
between linear variation for short shifts and logarithmic growth thereafter. -/
theorem bounded_shift_modulus (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    (he : EnergyControl N a C) (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    {h : ℕ} (hu : h ≤ N) (t : ℕ) :
    |S a N t - S a N (t-h)| ≤ 10*C*Real.log (1+(h:ℝ)/B) := by
  have hc := he.nonneg
  by_cases hb : (h:ℝ) ≤ B
  · refine ((bounded_shift ha h t).trans (small_bound hB hC (by positivity) hb)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hh : 1 ≤ h := by
    have hp : 0 < (h:ℝ) := lt_trans hB (lt_of_not_ge hb)
    exact_mod_cast hp
  let j := Nat.log 2 h
  have hd : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have dh : 2^j ≤ h := Nat.pow_log_le_self 2 (by omega)
  have hu' : h ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have hdu := dh.trans hu
  have hs : 1/2 ≤ Real.log (1+(h:ℝ)/B) := by
    refine lo_log2.trans (Real.log_le_log (by norm_num) ?_)
    have : 1 ≤ (h:ℝ)/B := (one_le_div hB).mpr (le_of_not_ge hb)
    linarith
  have ht (x : ℕ) : |S a N x - smooth a N (2^j) x| ≤
      4*C*Real.log (1+(h:ℝ)/B) := by
    refine (bounded_telescope ha he hB hC x j hdu).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast dh) hB.le) _
  apply (abs_sub_le _ (smooth a N (2^j) t) _).trans
  apply (add_le_add (ht t) (abs_sub_le _ (smooth a N (2^j) (t-h)) _)).trans
  rw [abs_sub_comm (smooth a N (2^j) (t-h))]
  linarith only [mul_le_mul_of_nonneg_left hs hc, ht (t-h),
    smooth_shift he hd hdu hh hu hu' t]

/-- Central-cut version of bounded_shift_modulus. -/
theorem bounded_modulus (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1)
    (he : EnergyControl N a C) (hB : 0 < B) (hC : ((N:ℝ)+1)*B ≤ C)
    (t : ℕ) (ht : t ≤ 2*N) :
    |S a N t - S a N N| ≤ 10*C*Real.log (1+(Nat.dist t N:ℝ)/B) := by
  have hd : Nat.dist t N ≤ N := by unfold Nat.dist; omega
  rcases le_total t N with h|h
  · have hx := bounded_shift_modulus ha he hB hC hd N
    rw [show N-Nat.dist t N = t by rw [Nat.dist_eq_sub_of_le h]; omega, abs_sub_comm] at hx
    exact hx
  · have hx := bounded_shift_modulus ha he hB hC hd t
    rw [show t-Nat.dist t N = N by rw [Nat.dist_eq_sub_of_le_right h]; omega] at hx
    exact hx

end TriangleMoments.Windows
end
