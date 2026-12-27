import TriangleMoments.Signal.Cancel

namespace TriangleMoments

/-! A concrete envelope for the frequency cancellation estimate.
Every convolution is an average on the integer interval `[-D, D]`.
The first forward difference telescopes to the two endpoints, so each
additional averaging step provides one further order of smoothness. -/

open Finset
namespace Cancellation

variable {f : ℤ → ℝ} {N D r j : ℕ} {i : ℤ} {c : ℝ}

/-- Uniform average over an interval with both endpoints included. -/
noncomputable def box (D : ℕ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  (∑ t ∈ range (2*D+1), f (i-D+t)) / (2*D+1 : ℝ)

/-- Repeated convolution by the uniform probability measure on `[-D,D]`. -/
noncomputable def smooth (D r : ℕ) (f : ℤ → ℝ) : ℤ → ℝ := (box D)^[r] f

lemma smooth_succ (D r : ℕ) (f : ℤ → ℝ) :
    smooth D (r+1) f = box D (smooth D r f) :=
  Function.iterate_succ_apply' _ _ _

lemma box_const (h : ∀ x : ℤ, i-D ≤ x → x ≤ i+D → f x = c) :
    box D f i = c := by
  unfold box
  have hs : (∑ t ∈ range (2*D+1), f (i-D+t)) = ∑ _t ∈ range (2*D+1), c := by
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    exact h _ (by omega) (by omega)
  rw [hs, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

lemma smooth_const (h : ∀ x : ℤ, i-↑(r*D) ≤ x → x ≤ i+↑(r*D) → f x = c) :
    smooth D r f i = c := by
  induction r generalizing i with
  | zero => exact h i (by simp) (by simp)
  | succ r ih =>
    rw [Nat.succ_mul] at h
    rw [smooth_succ]
    apply box_const
    intro y hy h'y
    apply ih
    intro x hx h'x
    exact h x (by omega) (by omega)

lemma smooth_unit (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (D r : ℕ) (i : ℤ) :
    0 ≤ smooth D r f i ∧ smooth D r f i ≤ 1 := by
  induction r generalizing i with
  | zero => exact hf i
  | succ r ih =>
    rw [smooth_succ, box]
    constructor
    · exact div_nonneg (sum_nonneg fun _ _ => (ih _).1) (by positivity)
    · rw [div_le_one (by positivity)]
      calc
        _ ≤ ∑ _t ∈ range (2*D+1), (1 : ℝ) := sum_le_sum fun _ _ => (ih _).2
        _ = _ := by simp

lemma smooth_symm (hf : ∀ x, f ((N:ℤ)-x) = f x) (D r : ℕ) (i : ℤ) :
    smooth D r f (N-i) = smooth D r f i := by
  induction r generalizing i with
  | zero => exact hf i
  | succ r ih =>
    rw [smooth_succ, box, box, ← sum_range_reflect _ (2*D+1)]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    convert ih (i-D+t) using 2
    omega

lemma box_step (D : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    diff 1 (box D f) i = (f (i+D+1) - f (i-D)) / (2*D+1 : ℝ) := by
  change box D f (i+1) - box D f i = _
  rw [box, box, ← sub_div, ← sum_sub_distrib]
  congr 1
  have h := sum_range_sub (fun t : ℕ => f (i-D+t)) (2*D+1)
  rw [show (i:ℤ)-D+↑(2*D+1 : ℕ) = i+D+1 by omega,
    Nat.cast_zero, add_zero] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro t _
  rw [show (i:ℤ)+1-D+t = i-D+↑(t+1) by omega]

lemma diff_box (D j : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    diff (j+1) (box D f) i =
      (diff j f (i+D+1) - diff j f (i-D)) / (2*D+1 : ℝ) := by
  induction j generalizing i with
  | zero => exact box_step D f i
  | succ j ih =>
    rw [diff_succ (j+1), ih, ih, diff_succ j, diff_succ j,
      show i + 1 + D + 1 = i + (D:ℤ) + 1 + 1 by omega,
      show i + 1 - D = i - (D:ℤ) + 1 by omega]
    ring

theorem smooth_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hD : 0 < D) (hj : j ≤ r) (i : ℤ) :
    |diff j (smooth D r f) i| ≤ (1/(D:ℝ))^j := by
  induction r generalizing j i with
  | zero =>
    have e : j = 0 := by omega
    subst j
    rw [pow_zero]
    exact (abs_of_nonneg (hf i).1).le.trans (hf i).2
  | succ r ih =>
    cases j with
    | zero =>
      rw [pow_zero]
      have h := smooth_unit hf D (r+1) i
      exact (abs_of_nonneg h.1).le.trans h.2
    | succ j =>
      rw [smooth_succ, diff_box, abs_div, abs_of_pos (show 0 < (2*D+1 : ℝ) by positivity)]
      have ha := ih (j := j) (by omega)
      calc
        _ ≤ ((1/(D:ℝ))^j + (1/(D:ℝ))^j) / (2*D+1 : ℝ) :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (ha _) (ha _)))
            (by positivity)
        _ = (1/(D:ℝ))^j * (2/(2*D+1 : ℝ)) := by ring
        _ ≤ _ := by
          rw [pow_succ]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

/-- Unsmoothed indicator of `[3N/8, 5N/8]`, restricted to integer arguments. -/
noncomputable def central (N : ℕ) (i : ℤ) : ℝ :=
  if 3*(N:ℤ) ≤ 8*i ∧ 8*i ≤ 5*(N:ℤ) then 1 else 0

lemma central_unit (N : ℕ) (i : ℤ) : 0 ≤ central N i ∧ central N i ≤ 1 := by
  unfold central
  split <;> norm_num

lemma central_symm (N : ℕ) (i : ℤ) : central N (N-i) = central N i := by
  unfold central
  split_ifs <;> first | rfl | omega

noncomputable def cutoff (N D r : ℕ) : ℤ → ℝ := smooth D r (central N)

lemma cutoff_supp (h : 16*(r*D) ≤ N) (hi : cutoff N D r i ≠ 0) :
    5*(N:ℤ) ≤ 16*i ∧ 16*i ≤ 11*(N:ℤ) := by
  by_contra hout
  apply hi
  apply smooth_const
  intro x hl hr
  rw [central, ite_eq_right (by omega)]

lemma cutoff_plateau (h : 16*(r*D) ≤ N)
    (hl : 7*(N:ℤ) ≤ 16*i) (hr : 16*i ≤ 9*(N:ℤ)) :
    cutoff N D r i = 1 := by
  apply smooth_const
  intro x hx hx'
  rw [central, ite_eq_left (by omega)]

/-- All properties used in the signal construction and the frequency estimate. -/
structure Profile (g : ℤ → ℝ) (N D r : ℕ) : Prop extends Envelope g (D:ℝ) N r where
  unit : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  symm : ∀ x, g (N-x) = g x
  outside : ∀ x, g x ≠ 0 → 5*(N:ℤ) ≤ 16*x ∧ 16*x ≤ 11*(N:ℤ)
  plateau : ∀ x, 7*(N:ℤ) ≤ 16*x → 16*x ≤ 9*(N:ℤ) → g x = 1

theorem cutoff_profile (hN : 4 ≤ N) (hD : 0 < D) (h : 16*(r*D) ≤ N) :
    Profile (cutoff N D r) N D r := by
  have hr : r ≤ r*D := by simpa only [mul_one] using Nat.mul_le_mul_left r (show 1 ≤ D from hD)
  refine ⟨Envelope.of_sixteenths ?_ ?_ (by omega), ?_, ?_, ?_, ?_⟩
  · exact fun _ hj => smooth_bound (central_unit N) hD hj
  · exact fun _ => cutoff_supp h
  · exact smooth_unit (central_unit N) D r
  · exact smooth_symm (central_symm N) D r
  · exact fun _ => cutoff_supp h
  · exact fun _ => cutoff_plateau h

/-- Integer smoothing radius used in the manuscript. -/
noncomputable def radius (N L : ℕ) : ℕ := ⌈(N:ℝ) / L⌉₊

variable {L : ℕ}

lemma radius_bounds (hL : 0 < L) (_hLN : L ≤ N) :
    N ≤ radius N L * L ∧ radius N L * L ≤ N + L := by
  have hL' : 0 < (L:ℝ) := by positivity
  have h₁ : (N:ℝ) / L ≤ (radius N L:ℝ) := Nat.le_ceil _
  have h₂ : (radius N L:ℝ) < (N:ℝ) / L + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · exact_mod_cast (div_le_iff₀ hL').mp h₁
  · have h₄ := (lt_div_iff₀ hL').mp
      (show (radius N L:ℝ) - 1 < (N:ℝ) / L by linarith)
    exact_mod_cast (show (radius N L:ℝ) * L ≤ N + L by linarith)

lemma radius_small (hL : 0 < L) (hLN : 8*L ≤ N) :
    16 * (L / 18 * radius N L) ≤ N := by
  have hh : 18 * (L / 18 * radius N L) ≤ N + L := by
    calc
      _ = radius N L * (L / 18 * 18) := by ring
      _ ≤ radius N L * L := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := (radius_bounds hL (by omega : L ≤ N)).2
  omega

theorem paper_profile (hN : 4 ≤ N) (hL : 0 < L) (hLN : 8*L ≤ N) :
    Profile (cutoff N (radius N L) (L/18)) N (radius N L) (L/18) := by
  have hr := radius_small hL hLN
  apply cutoff_profile hN _ (by omega)
  by_contra! hd
  have hc := (radius_bounds hL (by omega : L ≤ N)).1
  rw [Nat.eq_zero_of_le_zero hd, zero_mul] at hc
  omega

/-- Low-order cancellation with the explicit convolution and no smoothness hypotheses. -/
theorem cutoff_band {s v : ℕ} {freq : ℝ} (hN : 4 ≤ N) (hL : 0 < L) (hLN : 8*L ≤ N)
    (hs : 4*s ≤ L) (hlo : 2*(L:ℝ) ≤ freq) (hhi : 2*freq ≤ (N:ℝ)) (hv : v ≤ 1)
    (k u : ℕ) :
    ‖wave (phase (freq/N)) (term (cutoff N (radius N L) (L/18)) N k u v s)‖ ≤
      N * ((9:ℝ)/32)^(L/18) := by
  have h := paper_profile hN hL hLN
  apply h.toEnvelope.band (by omega) (L := (L:ℝ)) (by positivity) _ _ hlo hhi hv k u
  · exact_mod_cast (radius_bounds hL (by omega : L ≤ N)).1
  · exact_mod_cast hs

end Cancellation

end TriangleMoments
