import Mathlib

namespace TriangleMoments

/-! Local verification of the low-order cancellation argument in §4 of precision.tex.
All sequences live on the integers, with no periodic extension at the endpoints. -/

open Finset
open scoped Real

namespace Cancellation

/-- The forward difference of order `r`, with unit step. -/
abbrev diff (r : ℕ) (f : ℤ → ℝ) := (fwdDiff (1 : ℤ))^[r] f

variable {f g : ℤ → ℝ} {r j : ℕ} {i t : ℤ} {a b c d : ℝ}

lemma diff_succ (r : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    diff (r+1) f i = diff r f (i+1) - diff r f i := by
  rw [diff, Function.iterate_succ_apply']
  rfl

lemma diff_shift (r : ℕ) (f : ℤ → ℝ) (t i : ℤ) :
    diff r (fun x => f (x+t)) i = diff r f (i+t) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [diff_succ, diff_succ, ih, ih, show i + 1 + t = i + t + 1 by omega]

/-- All forward differences whose stencils are contained in `[i, i+r]`. -/
def Bounds (f : ℤ → ℝ) (a c : ℝ) (i : ℤ) (r : ℕ) : Prop :=
  ∀ (j : ℕ) (t : ℤ), i ≤ t → t + j ≤ i + r → |diff j f t| ≤ c * a^j

lemma Bounds.restrict (hf : Bounds f a c i r) (hl : i ≤ t) (hr : t+j ≤ i+r) :
    Bounds f a c t j :=
  fun m x hm hx => hf m x (by omega) (by omega)

lemma Bounds.step (hf : Bounds f a c i (r+1)) :
    Bounds (fwdDiff (1 : ℤ) f) a (c*a) i r := by
  intro j t hl hr
  have h := hf (j+1) t hl (by omega)
  rw [diff, Function.iterate_succ_apply] at h
  exact h.trans_eq (by ring)

lemma Bounds.shift (hf : Bounds f a c i (r+1)) :
    Bounds (fun x => f (x+1)) a c i r := by
  intro j t hl hr
  rw [diff_shift]
  exact hf j (t+1) (by omega) (by omega)

lemma diff_mul_step (r : ℕ) (f g : ℤ → ℝ) (i : ℤ) :
    diff (r+1) (f*g) i =
      diff r (f * fwdDiff (1 : ℤ) g) i +
        diff r (fwdDiff (1 : ℤ) f * (fun x => g (x+1))) i := by
  have h : fwdDiff (1 : ℤ) (f*g) = f * fwdDiff (1 : ℤ) g +
      fwdDiff (1 : ℤ) f * (fun x => g (x+1)) := by
    funext x
    simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
    ring
  rw [diff, Function.iterate_succ_apply, h, fwdDiff_iter_add]
  rfl

lemma diff_mul_bound (hf : Bounds f a c i r) (hg : Bounds g b d i r) :
    |diff r (f*g) i| ≤ c*d*(a+b)^r := by
  induction r generalizing f g c d with
  | zero =>
    have k := hg 0 i le_rfl (by omega)
    have l := hf 0 i le_rfl (by omega)
    rw [pow_zero, mul_one] at k l
    change |diff 0 f i * diff 0 g i| ≤ _
    rw [abs_mul, pow_zero, mul_one]
    exact mul_le_mul l k (abs_nonneg _) ((abs_nonneg _).trans l)
  | succ r ih =>
    rw [diff_mul_step]
    apply (abs_add_le _ _).trans
    have f0 : Bounds f a c i r := hf.restrict le_rfl (by omega)
    exact (add_le_add (ih f0 hg.step) (ih hf.step hg.shift)).trans_eq (by ring)

lemma Bounds.mul (hf : Bounds f a c i r) (hg : Bounds g b d i r) :
    Bounds (f*g) (a+b) (c*d) i r :=
  fun _ _ hl hr => diff_mul_bound (hf.restrict hl hr) (hg.restrict hl hr)

lemma diff_const_succ (j : ℕ) (x : ℤ) (c : ℝ) :
    diff (j+1) (fun _ => c) x = 0 := by
  induction j generalizing x with
  | zero => rw [diff_succ, show diff 0 (fun _ => c) = (fun _ => c) by rfl, sub_self]
  | succ j ih => rw [diff_succ (j+1), ih, ih, sub_self]

lemma Bounds.pow (hf : Bounds f a 1 i r) (s : ℕ) :
    Bounds (f^s) (s*a) 1 i r := by
  induction s with
  | zero =>
    intro j t hl hr
    rw [pow_zero]
    cases j with
    | zero => simp [diff]
    | succ j =>
      change |diff (j+1) (fun _ => 1) t| ≤ _
      rw [diff_const_succ]
      simp
  | succ s ih =>
    rw [pow_succ, Nat.cast_succ, show ((s : ℝ)+1)*a = s*a+a by ring]
    simpa only [one_mul] using ih.mul hf

variable {N k u v s : ℕ} {D : ℝ}

/-- Midpoint of two sample locations in the normalization of the moment. -/
noncomputable def midpoint (N k : ℕ) (i : ℤ) : ℝ :=
  (2 * (i : ℝ) + k) / (2 * N)

lemma midpoint_step (N k : ℕ) :
    fwdDiff (1 : ℤ) (midpoint N k) = fun _ => (1 : ℝ)/N := by
  funext i
  simp only [fwdDiff, midpoint, Int.cast_add, Int.cast_one]
  ring

lemma midpoint_bounds (hN : 0 < N) (hl : 0 ≤ i) (hr : i+r+k ≤ (N:ℤ)) :
    Bounds (midpoint N k) (1/N) 1 i r := by
  intro j t ht htr
  rw [one_mul]
  cases j with
  | zero =>
    change |midpoint N k t| ≤ _
    have ht0 : 0 ≤ (t:ℝ) := by exact_mod_cast (show 0 ≤ t by omega)
    have htk : 2 * (t:ℝ) + k ≤ 2 * N := by
      exact_mod_cast (show 2*t + (k:ℤ) ≤ 2 * N by omega)
    rw [midpoint, pow_zero, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 htk
  | succ j =>
    rw [diff, Function.iterate_succ_apply, midpoint_step]
    cases j with
    | zero =>
      change |(1:ℝ)/N| ≤ _
      rw [pow_one, abs_of_nonneg (by positivity)]
    | succ j =>
      change |diff (j+1) (fun _ => (1:ℝ)/N) t| ≤ _
      rw [diff_const_succ, abs_zero]
      positivity

lemma power_bounds (hN : 0 < N) (hl : 0 ≤ i) (hr : i+r+k ≤ (N:ℤ)) (s : ℕ) :
    Bounds ((midpoint N k)^s) (s/N) 1 i r := by
  simpa only [div_eq_mul_inv, one_mul] using (midpoint_bounds hN hl hr).pow s

/-- A forward stencil of length `j+1` meets the support if the difference is nonzero. -/
lemma diff_ne_zero (h : diff j f i ≠ 0) :
    ∃ t, i ≤ t ∧ t ≤ i+j ∧ f t ≠ 0 := by
  induction j generalizing i with
  | zero => exact ⟨i, le_rfl, by simp, h⟩
  | succ j ih =>
    rw [diff_succ] at h
    by_cases h0 : diff j f i = 0
    · rw [h0, sub_zero] at h
      obtain ⟨t, ht, ht', hf⟩ := ih h
      exact ⟨t, by omega, by omega, hf⟩
    · obtain ⟨t, ht, ht', hf⟩ := ih h0
      exact ⟨t, ht, by omega, hf⟩

/-- A uniform forward-difference bound through order `r` and a buffer at either end.
The right buffer includes one extra site for a shift by `v=1`. -/
structure Envelope (g : ℤ → ℝ) (D : ℝ) (N r : ℕ) : Prop where
  smooth : ∀ j ≤ r, ∀ x, |diff j g x| ≤ (1/D)^j
  supp : ∀ x, g x ≠ 0 → (r:ℤ)+1 ≤ x ∧ x ≤ (N:ℤ) - r - 1

/-- The support interval from the smoothed cutoff suffices as soon as
`r+1 ≤ 5N/16`. The integer inequalities accommodate either endpoint convention. -/
lemma Envelope.of_sixteenths
    (smooth : ∀ j ≤ r, ∀ x, |diff j g x| ≤ (1/D)^j)
    (supp : ∀ x, g x ≠ 0 → 5*(N:ℤ) ≤ 16*x ∧ 16*x ≤ 11*(N:ℤ))
    (margin : 16*(r+1) ≤ 5*N) : Envelope g D N r := by
  refine ⟨smooth, fun x hx => ?_⟩
  have := supp x hx
  omega

lemma Envelope.shift (h : Envelope g D N r) (t i : ℤ) :
    Bounds (fun x => g (x+t)) (1/D) 1 i r := by
  intro j x hl hr
  rw [diff_shift, one_mul]
  exact h.smooth j (by omega) _

/-- A single product from the expansion of the moment difference. -/
noncomputable def term (g : ℤ → ℝ) (N k u v s : ℕ) : ℤ → ℝ :=
  ((fun x => g (x + -(u:ℤ))) * (fun x => g (x + ((k:ℤ) - v)))) * (midpoint N k)^s

lemma term_val (g : ℤ → ℝ) (N k u v s : ℕ) (i : ℤ) :
    term g N k u v s i =
      g (i-u) * g (i+k-v) * ((2 * (i:ℝ) + k) / (2 * N))^s := by
  simp only [term, Pi.mul_apply, Pi.pow_apply, midpoint, sub_eq_add_neg]
  rw [show i + (k + -(v:ℤ)) = i + (k:ℤ) + -v by omega]

lemma Envelope.window (h : Envelope g D N r) (hv : v ≤ 1)
    (hne : diff j (term g N k u v s) i ≠ 0) :
    (r:ℤ)+1 - j ≤ i ∧ i+k+r ≤ (N:ℤ) := by
  obtain ⟨t, ht, ht', hne⟩ := diff_ne_zero hne
  rw [term_val] at hne
  have left : g (t-u) ≠ 0 := fun hz => hne (by rw [hz, zero_mul, zero_mul])
  have right : g (t+k-v) ≠ 0 := fun hz => hne (by rw [hz, mul_zero, zero_mul])
  have h₁ := (h.supp _ left).1
  have h₂ := (h.supp _ right).2
  omega

theorem Envelope.term_bound (h : Envelope g D N r) (hD : 0 < D) (hN : 0 < N)
    (hv : v ≤ 1) (k u s : ℕ) (i : ℤ) :
    |diff r (term g N k u v s) i| ≤ (2/D + (s:ℝ)/N)^r := by
  by_cases hz : diff r (term g N k u v s) i = 0
  · rw [hz, abs_zero]
    positivity
  obtain ⟨hl, hr⟩ := h.window hv hz
  have hm := power_bounds (i := i) (r := r) (k := k) hN (by omega) (by omega) s
  have ha := (h.shift (-(u:ℤ)) i).mul (h.shift ((k:ℤ)-v) i)
  have hb := diff_mul_bound ha hm
  simpa only [term, one_mul, show (1:ℝ)/D + 1/D = 2/D by ring] using hb

variable {z : ℂ} {S : Finset ℤ}

/-- Finite Fourier sum, written as a sum over the whole integer lattice. -/
noncomputable def wave (z : ℂ) (f : ℤ → ℝ) : ℂ :=
  ∑' i : ℤ, z^i * (f i : ℂ)

lemma wave_eq_sum (z : ℂ) (hf : ∀ i, f i ≠ 0 → i ∈ S) :
    wave z f = ∑ i ∈ S, z^i * (f i : ℂ) := by
  apply tsum_eq_sum
  intro i hi
  have h : f i = 0 := by_contra fun he => hi (hf i he)
  simp [h]

/-- The forward convention gives the multiplier `(1-z)/z`.
The support assumption justifies the change of variable without boundary terms. -/
theorem wave_step (hz : z ≠ 0) (hf : ∀ i, f i ≠ 0 → i ∈ S) :
    z * wave z (fwdDiff (1 : ℤ) f) = (1-z) * wave z f := by
  let F (i : ℤ) := z^i * (f i : ℂ)
  have hm : Summable F := by
    apply summable_of_ne_finset_zero (s := S)
    intro i hi
    have h : f i = 0 := by_contra fun he => hi (hf i he)
    simp [F, h]
  have hs : Summable (fun i => F (i+1)) :=
    hm.comp_injective (Equiv.addRight (1 : ℤ)).injective
  have shift : (∑' i, F (i+1)) = ∑' i, F i := (Equiv.addRight (1 : ℤ)).tsum_eq F
  calc
    _ = ∑' i, (F (i+1) - z * F i) := by
      rw [wave, ← tsum_mul_left]
      apply tsum_congr
      intro i
      simp only [F, fwdDiff, zpow_add_one₀ hz, Complex.ofReal_sub]
      ring
    _ = _ := by
      rw [hs.tsum_sub (hm.mul_left z), shift, tsum_mul_left]
      change wave z f - z * wave z f = _
      ring

theorem wave_diff (hz : ‖z‖ = 1)
    (hf : ∀ j ≤ r, ∀ i, diff j f i ≠ 0 → i ∈ S) :
    ‖wave z (diff r f)‖ = ‖1-z‖^r * ‖wave z f‖ := by
  induction r with
  | zero => simp [diff]
  | succ r ih =>
    have hz0 : z ≠ 0 := fun he => by simp [he] at hz
    have eq := congrArg norm (wave_step hz0 (hf r (by omega)))
    rw [norm_mul, norm_mul, hz, one_mul] at eq
    rw [diff, Function.iterate_succ_apply']
    exact eq.trans (by rw [ih (fun j hj => hf j (by omega))]; ring)

theorem wave_bound (hz : ‖z‖ = 1)
    (hf : ∀ i, f i ≠ 0 → i ∈ S) (ha : ∀ i, |f i| ≤ a) :
    ‖wave z f‖ ≤ S.card * a := by
  rw [wave_eq_sum _ hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, a := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_zpow, hz, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact ha i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma Envelope.support (h : Envelope g D N r) (hv : v ≤ 1) (k u s : ℕ) :
    ∀ j ≤ r, ∀ i, diff j (term g N k u v s) i ≠ 0 → i ∈ Icc (1:ℤ) (N-k-r:ℤ) := by
  intro j hj i hne
  have := h.window hv hne
  rw [mem_Icc]
  omega

lemma Envelope.diagonal (h : Envelope g D N r) (hv : v ≤ 1) (k u s : ℕ) (z : ℂ) :
    wave z (term g N k u v s) =
      ∑ i ∈ Icc (1:ℤ) ((N:ℤ)-k), z^i * (term g N k u v s i : ℂ) := by
  apply wave_eq_sum
  intro i hi
  have hw := h.window hv (j := 0) (i := i) (s := s) (u := u) (k := k) hi
  rw [mem_Icc]
  omega

theorem Envelope.wave_bound (h : Envelope g D N r) (hD : 0 < D) (hN : 0 < N)
    (hv : v ≤ 1) (k u s : ℕ) (hz : ‖z‖ = 1) :
    ‖1-z‖^r * ‖wave z (term g N k u v s)‖ ≤ N * (2/D + (s:ℝ)/N)^r := by
  have hs := h.support hv k u s
  rw [← wave_diff hz hs]
  apply (Cancellation.wave_bound hz (hs r le_rfl) (h.term_bound hD hN hv k u s)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (Icc (1:ℤ) (N-k-r:ℤ)).card ≤ N by rw [Int.card_Icc]; omega)

/-- Exponential notation `e(x) = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma phase_zpow (x : ℝ) (i : ℤ) : phase x ^ i = phase (x * i) := by
  unfold phase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma phase_gap {x : ℝ} (hx : 0 ≤ x) (hx' : 2*x ≤ 1) :
    4*x ≤ ‖1 - phase x‖ := by
  rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2 * π * x)/2 = π*x by ring]
  apply le_trans _ (le_abs_self _)
  have hy : π*x ≤ π/2 := by nlinarith [Real.pi_pos]
  have hh := Real.mul_le_sin (show 0 ≤ π*x by positivity) hy
  rw [show 2/π * (π*x) = 2*x by field_simp] at hh
  linarith

variable {L freq : ℝ}

/-- The entire section 4 frequency band obeys the same bound, including
`s=0` and `k ≥ N`. The count is at most `N` because the envelope absorbs the shifts. -/
theorem Envelope.band (h : Envelope g D N r) (hN : 0 < N) (hL : 0 < L)
    (hD : (N:ℝ) ≤ D*L) (hs : 4*(s:ℝ) ≤ L)
    (hlo : 2*L ≤ freq) (hhi : 2*freq ≤ (N:ℝ)) (hv : v ≤ 1) (k u : ℕ) :
    ‖wave (phase (freq/N)) (term g N k u v s)‖ ≤ N * ((9:ℝ)/32)^r := by
  have hN' : 0 < (N:ℝ) := by positivity
  have hD' : 0 < D := pos_of_mul_pos_left (by linarith : 0 < D*L) hL.le
  have hfreq : 0 < freq := by linarith
  have hgap := phase_gap (show 0 ≤ freq/N by positivity)
    (by rw [← mul_div_assoc]; exact (div_le_one hN').2 hhi)
  have hp : 0 < ‖1 - phase (freq/N)‖ := lt_of_lt_of_le (by positivity) hgap
  have hd : 2/D ≤ 2*L/N := by
    rw [div_le_div_iff₀ hD' (by positivity)]
    nlinarith
  have hq : 2/D + (s:ℝ)/N ≤ ‖1 - phase (freq/N)‖ * (9/32) := by
    have he : 2/D + (s:ℝ)/N ≤ (4*(freq/N))*(9/32) := by
      apply (add_le_add_left hd _).trans
      field_simp
      linarith
    exact he.trans (mul_le_mul_of_nonneg_right hgap (by norm_num))
  apply (mul_le_mul_iff_right₀ (pow_pos hp r)).mp
  refine (h.wave_bound hD' hN hv k u s (phase_norm _)).trans ?_
  calc
    _ ≤ (N:ℝ) * (‖1 - phase (freq/N)‖ * (9/32))^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq r) hN'.le
    _ = _ := by rw [mul_pow]; ring

theorem Envelope.band_sum (h : Envelope g D N r) (hN : 0 < N) (hL : 0 < L)
    (hD : (N:ℝ) ≤ D*L) (hs : 4*(s:ℝ) ≤ L)
    (hlo : 2*L ≤ freq) (hhi : 2*freq ≤ (N:ℝ)) (hv : v ≤ 1) (k u : ℕ) :
    ‖∑' i : ℤ, phase (freq * i / N) *
      ((g (i-u) * g (i+k-v) * ((2 * (i:ℝ) + k) / (2 * N))^s : ℝ) : ℂ)‖ ≤
      N * ((9:ℝ)/32)^r := by
  have hm := h.band hN hL hD hs hlo hhi hv k u
  rw [wave] at hm
  simpa only [phase_zpow, term_val, div_mul_eq_mul_div] using hm

/-- The looser estimate used to sum over the low orders in the paper. -/
theorem Envelope.paper_bound (h : Envelope g D N r) (hN : 0 < N) (hL : 0 < L)
    (hD : (N:ℝ) ≤ D*L) (hs : 4*(s:ℝ) ≤ L)
    (hlo : 2*L ≤ freq) (hhi : 2*freq ≤ (N:ℝ)) (hv : v ≤ 1) (k u : ℕ) :
    ‖wave (phase (freq/N)) (term g N k u v s)‖ ≤ 2 * N * ((9:ℝ)/32)^r := by
  apply (h.band hN hL hD hs hlo hhi hv k u).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end Cancellation

end TriangleMoments
