import TriangleMoments.High.PadDef

/-!
Pair the extra zeros at -1 with the rightmost cardinal factors. The
coefficient of X in (y-NX)(1+X) is y-N, so each paired numerator costs
at most 2N before division by 1+x at the distinguished node x.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel

variable {N k t r : ℕ}

private lemma tail_power {M : Type*} [CommMonoid M] (a : M) {d r : ℕ} (hr : r ≤ d) :
    (∏ j ∈ range d, if d-r ≤ j then a else 1) = a^r := by
  have he : {j ∈ range d | d-r ≤ j} = Ico (d-r) d := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico, and_comm]
  rw [← prod_filter, he, prod_const, Nat.card_Ico, Nat.sub_sub_self hr]

private lemma pad_factors (d : ℕ) (p : ℕ → ℝ[X]) (w : ℕ → ℝ)
    (h : ∀ j < d, mass (p j) ≤ w j) :
    mass (∏ j ∈ range d, C ((j:ℝ)+1)⁻¹ * p j) ≤
      (∏ j ∈ range d, w j) / d.factorial := by
  induction d with
  | zero => simp [mass_one]
  | succ d ih =>
    have hh := ih fun j hj => h j (by omega)
    rw [prod_range_succ, Nat.factorial_succ, prod_range_succ]
    apply (mass_mul _ _).trans
    apply (mul_le_mul hh
      ((mass_C_mul _ _).trans (mul_le_mul_of_nonneg_left (h d (by omega)) (abs_nonneg _)))
      (mass_nonneg _) ((mass_nonneg _).trans hh)).trans_eq
    rw [abs_of_nonneg (by positivity : 0 ≤ ((d:ℝ)+1)⁻¹)]
    push_cast
    rw [div_mul_eq_div_div_swap]
    ring

private lemma pad_factors_tail {d r : ℕ} (hr : r ≤ d)
    (p : ℕ → ℝ[X]) (w : ℕ → ℝ) (L : ℝ[X]) (α : ℝ)
    (h : ∀ j < d, mass (p j) ≤ w j)
    (h' : ∀ j < d, d-r ≤ j → mass (p j * L) ≤ w j * α) :
    mass ((∏ j ∈ range d, C ((j:ℝ)+1)⁻¹ * p j) * L^r) ≤
      α^r * ((∏ j ∈ range d, w j) / d.factorial) := by
  let Q (j : ℕ) := if d-r ≤ j then L else 1
  let a (j : ℕ) := if d-r ≤ j then α else 1
  have hh (j : ℕ) (hj : j < d) : mass (p j * Q j) ≤ w j * a j := by
    by_cases he : d-r ≤ j
    · simpa only [Q, a, ite_eq_left he] using h' j hj he
    · simpa only [Q, a, ite_eq_right he, mul_one] using h j hj
  have ht := pad_factors d (fun j => p j * Q j) (fun j => w j * a j) hh
  simp only [← mul_assoc, prod_mul_distrib, Q, a, tail_power _ hr] at ht
  rw [prod_mul_distrib]
  exact ht.trans_eq (by ring)

private lemma pad_linear (a : ℝ) (ha : 0 ≤ a) :
    mass (C a * X) ≤ a := by
  simpa only [mass_X, mul_one, abs_of_nonneg ha] using mass_C_mul a X

lemma paired_mass {n y : ℝ} (hy : 0 ≤ y) (hyn : y ≤ n) :
    mass ((C y - C n * X) * (1+X)) ≤ 2*n := by
  have hn := hy.trans hyn
  rw [show (C y - C n * X) * (1+X) =
      C y - C (n-y) * X - C n * X^2 by rw [map_sub]; ring]
  apply (mass_sub _ _).trans
  have h₂ : mass (C n * X^2) ≤ n :=
    (mass_X_pow _ _).trans ((Interpolation.mass_C_le _).trans_eq (abs_of_nonneg hn))
  have h₁ : mass (C y - C (n-y) * X) ≤ y + (n-y) :=
    (mass_sub _ _).trans (add_le_add ((Interpolation.mass_C_le _).trans_eq (abs_of_nonneg hy))
      (pad_linear _ (sub_nonneg.mpr hyn)))
  linarith only [h₁,h₂]

private lemma paired_weight {n y x w : ℝ} (hy : 0 ≤ y) (hyn : y ≤ n)
    (hx : 1/3 ≤ x) (hw : 15*n ≤ 8*w) :
    mass ((C y - C n * X) * (C (1+x)⁻¹ * (1+X))) ≤ w * (4/5) := by
  have hn := hy.trans hyn
  have hw' : 0 ≤ w := by linarith
  have hx' : 0 < 1+x := by linarith
  rw [mul_left_comm]
  apply (mass_C_mul _ _).trans
  rw [abs_of_pos (by positivity : 0 < (1+x)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (paired_mass hy hyn) (by positivity)).trans
  rw [inv_mul_le_iff₀ hx']
  linarith only [hw, mul_le_mul_of_nonneg_left hx hw']

private lemma pad_ratio {m : ℕ} (ht : t ≤ m) (w : ℕ) :
    ((w+1).ascFactorial m:ℝ) / ((t.factorial:ℝ)*(m-t).factorial) =
      ((w+m).choose m:ℝ) * m.choose t := by
  rw [div_eq_iff (by positivity)]
  have hc : (m.choose t:ℝ) * t.factorial * (m-t).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  rw [mul_assoc, ← mul_assoc (m.choose t:ℝ), hc]
  apply mul_left_cancel₀ (show (w.factorial:ℝ) ≠ 0 by positivity)
  rw [← mul_assoc _ _ (m.factorial:ℝ), mul_comm (w.factorial:ℝ) ((w+m).choose m:ℝ)]
  exact_mod_cast (Nat.factorial_mul_ascFactorial w m).trans
    (Nat.add_choose_mul_factorial_mul_factorial w m).symm

/-- Each extra order saves a factor of at least 5/4 on the central
left half of each of the first r+1 lags. -/
theorem padded_mass_strong {N k t r : ℕ} (hN : 8 ≤ N) (hr : 8*r ≤ N) (hk : k ≤ r)
    (ht : order N k ≤ 3*t) (hu : 2*(t+1) ≤ N-k) :
    mass (padded N k t r) ≤
      (4/5:ℝ)^r * (((2*N).choose (order N k):ℝ) * (order N k).choose t) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd : t ≤ order N k := by unfold order; omega
  have hdr : r ≤ order N k - t := by unfold order; omega
  have hmid : 1/3 ≤ Moments.midpoint N k (t+1) := by
    unfold Moments.midpoint
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (show 1*(2*N) ≤ (2*(t+1)+k)*3 by unfold order at ht; omega)
  let w : ℕ → ℝ := fun j => ((N+k+1+1+j:ℕ):ℝ)
  let x := Moments.midpoint N k (t+1)
  let y (j : ℕ) := offset k + ((t:ℝ)+(j+1))
  have hleft := pad_factors t
      (fun j => C (N:ℝ) * X - C (offset k + ((t:ℝ)-(j+1)))) (fun j => w (t-1-j)) (by
    intro j hj
    have hjt : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
    have hc : ((t-1-j:ℕ):ℝ)+1+j=t := by exact_mod_cast (show t-1-j+1+j=t by omega)
    apply (mass_sub _ _).trans
    apply (add_le_add (pad_linear _ hn.le) (Interpolation.mass_C_le _)).trans
    rw [abs_of_nonneg (add_nonneg (by unfold offset; positivity) (sub_nonneg.mpr hjt))]
    unfold w offset
    push_cast
    linarith only [hc, Nat.cast_nonneg (α:=ℝ) k])
  have hright := pad_factors_tail hdr (fun j => C (y j) - C (N:ℝ) * X)
      (fun j => w (t+j)) (C (1+x)⁻¹ * (1+X)) (4/5) (by
    intro j _
    apply (mass_sub _ _).trans
    apply (add_le_add (Interpolation.mass_C_le _) (pad_linear _ hn.le)).trans
    unfold y offset
    rw [abs_of_nonneg (by positivity)]
    unfold w
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) k]) (by
    intro j hj hj'
    have hy : 0 ≤ y j := by unfold y offset; positivity
    have hyn : y j ≤ N := by
      have hh : 2*(1+(t:ℝ)+(j+1))+k ≤ 2*(N:ℝ) := by
        exact_mod_cast (show 2*(1+t+(j+1))+k ≤ 2*N by unfold order at hj; omega)
      unfold y offset
      linarith only [hh]
    have hw : 15*(N:ℝ) ≤ 8*w (t+j) := by
      unfold w
      exact_mod_cast (show 15*N ≤ 8*(N+k+1+1+(t+j)) by unfold order at hj'; omega)
    exact paired_weight hy hyn hmid hw)
  rw [padded, basis, mul_assoc]
  apply (mass_mul _ _).trans
  apply (mul_le_mul hleft hright (mass_nonneg _) ((mass_nonneg _).trans hleft)).trans_eq
  have hv := pad_ratio hd (N+k+1)
  rw [show N+k+1+order N k=2*N by unfold order; omega] at hv
  rw [mul_left_comm, div_mul_div_comm, prod_range_reflect w t,
    ← prod_range_add w t (order N k-t), Nat.add_sub_of_le hd, ← hv,
    Nat.ascFactorial_eq_prod_range]
  simp only [w, Nat.cast_prod]

theorem padded_mass {N k t r : ℕ} (hN : 8 ≤ N) (hr : 8*r ≤ N) (hk : k ≤ r)
    (ht : order N k ≤ 3*t) (hu : 2*(t+1) ≤ N-k) :
    mass (padded N k t r) ≤
      (7/8:ℝ)^r * (((2*N).choose (order N k):ℝ) * (order N k).choose t) := by
  exact (padded_mass_strong hN hr hk ht hu).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))

end TriangleMoments.LagInterpolation
end
