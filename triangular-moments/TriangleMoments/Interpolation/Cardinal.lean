import TriangleMoments.Estimator.Mass

/-! Lagrange interpolation at the uniform grid 0, 1/m, ..., 1.
The two products run through nodes on either side of the selected one.
Each denominator is a positive integer distance in the unscaled grid. -/

noncomputable section
namespace TriangleMoments.Interpolation
open Polynomial Finset CutKernel

variable {m t u : ℕ}

/-- Cardinal polynomial for the node t/m. -/
def cardinal (m t : ℕ) : ℝ[X] :=
  (∏ j ∈ range t, C ((j:ℝ) + 1)⁻¹ *
    (C (m:ℝ) * X - C ((t:ℝ) - (j+1)))) *
  (∏ j ∈ range (m-t), C ((j:ℝ) + 1)⁻¹ *
    (C ((t:ℝ) + (j+1)) - C (m:ℝ) * X))

private theorem shifted_eval (hm : 0 < m) (t u : ℕ) :
    (cardinal m t).eval ((u:ℝ)/m) =
      (∏ j ∈ range t, ((j:ℝ) + 1)⁻¹ * (u - ((t:ℝ) - (j+1)))) *
      (∏ j ∈ range (m-t), ((j:ℝ) + 1)⁻¹ * ((t:ℝ) + (j+1) - u)) := by
  simp only [cardinal, eval_mul, eval_prod, eval_C, eval_sub, eval_X,
    mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)]

theorem cardinal_eval (hm : 0 < m) (hu : u ≤ m) (t : ℕ) :
    (cardinal m t).eval ((u:ℝ)/m) = if u = t then 1 else 0 := by
  rw [shifted_eval hm]
  rcases lt_trichotomy u t with h|h|h
  · rw [ite_eq_right h.ne, prod_eq_zero (mem_range.mpr (by omega : t-u-1 < t)), zero_mul]
    have he : ((t-u-1:ℕ):ℝ) + 1 + u = t := by exact_mod_cast (show t-u-1+1+u=t by omega)
    rw [show (u:ℝ) - (t - (((t-u-1:ℕ):ℝ) + 1)) = 0 by linarith, mul_zero]
  · subst u
    rw [ite_eq_left rfl]
    have ha (j : ℕ) : (t:ℝ) - (t - (j+1)) = j+1 := by ring
    have hb (j : ℕ) : (t:ℝ) + (j+1) - t = j+1 := by ring
    have hc (j : ℕ) : ((j:ℝ)+1)⁻¹ * (j+1) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [ha, hb, hc, prod_const_one, one_mul]
  · rw [ite_eq_right h.ne', prod_eq_zero (mem_range.mpr (by omega : u-t-1 < m-t)), mul_zero]
    have he : (t:ℝ) + (((u-t-1:ℕ):ℝ) + 1) = u :=
      by exact_mod_cast (show t+(u-t-1+1)=u by omega)
    rw [he, sub_self, mul_zero]

theorem mass_C_le (r : ℝ) : mass (C r) ≤ |r| := by
  simpa only [mul_one, mass_one] using mass_C_mul r 1

private theorem mass_product (t : ℕ) (p : ℕ → ℝ[X]) (w : ℕ → ℝ)
    (h : ∀ j < t, mass (p j) ≤ w j) :
    mass (∏ j ∈ range t, C ((j:ℝ) + 1)⁻¹ * p j) ≤
      (∏ j ∈ range t, w j) / t.factorial := by
  induction t with
  | zero => simp [mass_one]
  | succ t ih =>
    have hh := ih fun j hj => h j (by omega)
    rw [prod_range_succ, Nat.factorial_succ, prod_range_succ]
    apply (mass_mul _ _).trans
    apply (mul_le_mul hh
      ((mass_C_mul _ _).trans (mul_le_mul_of_nonneg_left (h t (by omega)) (abs_nonneg _)))
      (mass_nonneg _) ((mass_nonneg _).trans hh)).trans_eq
    rw [abs_of_nonneg (by positivity : 0 ≤ ((t:ℝ)+1)⁻¹)]
    push_cast
    rw [div_mul_eq_div_div_swap]
    ring

private theorem choose_product (ht : t ≤ m) :
    ((m+1).ascFactorial m : ℝ) / ((t.factorial:ℝ) * (m-t).factorial) =
      ((m+m).choose m : ℝ) * m.choose t := by
  rw [div_eq_iff (by positivity)]
  have hc : (m.choose t:ℝ) * t.factorial * (m-t).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  rw [mul_assoc, ← mul_assoc (m.choose t : ℝ), hc]
  apply mul_left_cancel₀ (show (m.factorial:ℝ) ≠ 0 by positivity)
  rw [mul_comm _ (((m+m).choose m : ℝ) * m.factorial)]
  exact_mod_cast (Nat.factorial_mul_ascFactorial m m).trans
    (Nat.add_choose_mul_factorial_mul_factorial m m).symm

/-- Control the absolute coefficient sum by a factorial ratio.  Replacing
each left-hand numerator index s by s+1 bounds the unnormalized product
by (m+1)⋯(2m), independently of the selected node. -/
theorem cardinal_mass (ht : t ≤ m) :
    mass (cardinal m t) ≤ ((m+m).choose m : ℝ) * m.choose t := by
  have hx : mass (C (m:ℝ) * X) ≤ (m:ℝ) := by
    simpa [mass_X] using mass_C_mul (m:ℝ) X
  let w : ℕ → ℝ := fun j => ((m+1+j:ℕ):ℝ)
  have hleft := mass_product t (fun j => C (m:ℝ) * X - C ((t:ℝ) - (j+1)))
      (fun j => w (t-1-j)) (by
    intro j hj
    have hjt : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
    have hc : ((t-1-j:ℕ):ℝ)+1+j=t := by exact_mod_cast (show t-1-j+1+j=t by omega)
    apply (mass_sub _ _).trans
    apply (add_le_add hx (mass_C_le _)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hjt)]
    unfold w
    push_cast
    linarith)
  have hright := mass_product (m-t) (fun j => C ((t:ℝ) + (j+1)) - C (m:ℝ) * X)
      (fun j => w (t+j)) (by
    intro j _
    apply (mass_sub _ _).trans
    apply (add_le_add (mass_C_le _) hx).trans
    rw [abs_of_nonneg (by positivity)]
    unfold w
    push_cast
    linarith)
  unfold cardinal
  apply (mass_mul _ _).trans
  apply (mul_le_mul hleft hright (mass_nonneg _) ((mass_nonneg _).trans hleft)).trans_eq
  rw [div_mul_div_comm, prod_range_reflect w t, ← prod_range_add w t (m-t),
    Nat.add_sub_of_le ht, ← choose_product ht, Nat.ascFactorial_eq_prod_range]
  simp only [w, Nat.cast_prod]

end TriangleMoments.Interpolation
end
