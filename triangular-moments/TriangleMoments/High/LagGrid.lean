import TriangleMoments.Interpolation.Cardinal
import TriangleMoments.Recovery

/-!
Interpolation on each lag uses its own translated mesh at spacing 1/N.
Write m = N-k-1. The m unnormalised factors of a cardinal polynomial
cost at most (2N)!/(N+k+1)! in absolute coefficient mass. The factorial
denominators give the sharper bound choose(2N,m) choose(m,t) at node t.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel Moments

variable {N k t u i : ℕ} {B : ℝ}

/-- The highest interpolation order needed for lag k < N. -/
def order (N k : ℕ) : ℕ := N-k-1

/-- The first node, in units of the mesh size 1/N. -/
def offset (k : ℕ) : ℝ := 1 + (k:ℝ)/2

/-- Cardinal polynomial at the zero-based node t on lag k. The positive
denominators are the distances to preceding and following nodes in grid units. -/
def basis (N k t : ℕ) : ℝ[X] :=
  (∏ j ∈ range t, C ((j:ℝ)+1)⁻¹ *
    (C (N:ℝ) * X - C (offset k + ((t:ℝ)-(j+1))))) *
  (∏ j ∈ range (order N k-t), C ((j:ℝ)+1)⁻¹ *
    (C (offset k + ((t:ℝ)+(j+1))) - C (N:ℝ) * X))

private lemma eval_shift {x : ℝ} (hx : (N:ℝ)*x = offset k + u) (t : ℕ) :
    (basis N k t).eval x =
      (∏ j ∈ range t, ((j:ℝ)+1)⁻¹ * (u - ((t:ℝ)-(j+1)))) *
      (∏ j ∈ range (order N k-t), ((j:ℝ)+1)⁻¹ * ((t:ℝ)+(j+1)-u)) := by
  simp only [basis, eval_mul, eval_prod, eval_C, eval_sub, eval_X, hx, show ∀ a b : ℝ, offset k + a - (offset k + b) = a - b from fun _ _ => by ring]

theorem basis_eval (hk : k < N) (hu : u ≤ order N k) (t : ℕ) :
    (basis N k t).eval (Moments.midpoint N k (u+1)) = if u = t then 1 else 0 := by
  have hx : (N:ℝ)*Moments.midpoint N k (u+1) = offset k + u := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Moments.midpoint, offset]
    push_cast
    field_simp
    ring
  rw [eval_shift hx]
  rcases lt_trichotomy u t with h|h|h
  · rw [ite_eq_right h.ne, prod_eq_zero (mem_range.mpr (by omega : t-u-1 < t)), zero_mul]
    have he : ((t-u-1:ℕ):ℝ)+1+u = t :=
      by exact_mod_cast (show t-u-1+1+u=t by omega)
    rw [show (u:ℝ)-(t-(((t-u-1:ℕ):ℝ)+1)) = 0 by linarith, mul_zero]
  · subst u
    rw [ite_eq_left rfl]
    have ha (j : ℕ) : (t:ℝ)-(t-(j+1)) = j+1 := by ring
    have hb (j : ℕ) : (t:ℝ)+(j+1)-t = j+1 := by ring
    have hc (j : ℕ) : ((j:ℝ)+1)⁻¹ * (j+1) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [ha,hb,hc,prod_const_one,one_mul]
  · rw [ite_eq_right h.ne', prod_eq_zero (mem_range.mpr (by omega : u-t-1 < order N k-t)),
      mul_zero]
    have he : (t:ℝ)+(((u-t-1:ℕ):ℝ)+1) = u :=
      by exact_mod_cast (show t+(u-t-1+1)=u by omega)
    rw [he,sub_self,mul_zero]

private lemma mass_factors (t : ℕ) (p : ℕ → ℝ[X]) (w : ℕ → ℝ)
    (h : ∀ j < t, mass (p j) ≤ w j) :
    mass (∏ j ∈ range t, C ((j:ℝ)+1)⁻¹ * p j) ≤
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

private lemma factorial_ratio {m : ℕ} (ht : t ≤ m) (w : ℕ) :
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

theorem basis_mass (hk : k < N) (ht : t ≤ order N k) :
    mass (basis N k t) ≤ ((2*N).choose (order N k):ℝ) * (order N k).choose t := by
  have hx : mass (C (N:ℝ) * X) ≤ (N:ℝ) := by
    simpa [mass_X] using mass_C_mul (N:ℝ) X
  let w : ℕ → ℝ := fun j => ((N+k+1+1+j:ℕ):ℝ)
  have hleft := mass_factors t
      (fun j => C (N:ℝ) * X - C (offset k + ((t:ℝ)-(j+1)))) (fun j => w (t-1-j)) (by
    intro j hj
    have hjt : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
    have hc : ((t-1-j:ℕ):ℝ)+1+j=t := by exact_mod_cast (show t-1-j+1+j=t by omega)
    apply (mass_sub _ _).trans
    apply (add_le_add hx (Interpolation.mass_C_le _)).trans
    rw [abs_of_nonneg (add_nonneg (by unfold offset; positivity) (sub_nonneg.mpr hjt))]
    unfold w offset
    push_cast
    linarith only [hc, Nat.cast_nonneg (α:=ℝ) k])
  have hright := mass_factors (order N k-t)
      (fun j => C (offset k + ((t:ℝ)+(j+1))) - C (N:ℝ) * X) (fun j => w (t+j)) (by
    intro j _
    apply (mass_sub _ _).trans
    apply (add_le_add (Interpolation.mass_C_le _) hx).trans
    unfold offset
    rw [abs_of_nonneg (by positivity)]
    unfold w
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) k])
  unfold basis
  apply (mass_mul _ _).trans
  apply (mul_le_mul hleft hright (mass_nonneg _) ((mass_nonneg _).trans hleft)).trans_eq
  have hv := factorial_ratio ht (N+k+1)
  rw [show N+k+1+order N k=2*N by unfold order; omega] at hv
  rw [div_mul_div_comm, prod_range_reflect w t, ← prod_range_add w t (order N k-t),
    Nat.add_sub_of_le ht, ← hv, Nat.ascFactorial_eq_prod_range]
  simp only [w, Nat.cast_prod]

/-- Interpolate the desired weight at the m+1 samples on one lag. The
argument of the weight is the original one-based row index. -/
def grid (N k : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ t ∈ range (order N k+1), C (f (t+1)) * basis N k t

theorem grid_eval (hk : k < N) (hi : i ∈ Moments.diag N k) (f : ℕ → ℝ) :
    (grid N k f).eval (Moments.midpoint N k i) = f i := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hu : i-1 ≤ order N k := by unfold order; omega
  have he (t : ℕ) : (basis N k t).eval (Moments.midpoint N k i) =
      if i-1 = t then 1 else 0 := by
    simpa only [Nat.sub_add_cancel hi₁] using basis_eval hk hu t
  rw [grid, eval_finsetSum]
  simp only [eval_mul, eval_C, he, mul_ite, mul_one, mul_zero]
  simp [sum_ite_eq, Nat.lt_succ_of_le hu, Nat.sub_add_cancel hi₁]

/-- The coefficient mass decays with lag. Keeping this dependence removes
a factor N when combining the estimators. -/
theorem grid_mass (hk : k < N) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Moments.diag N k, |f i| ≤ B) :
    mass (grid N k f) ≤ B * ((2*N).choose (order N k):ℝ) * 2^(order N k) := by
  apply (mass_sum _ _).trans
  calc
    _ ≤ ∑ t ∈ range (order N k+1), B * ((2*N).choose (order N k):ℝ) *
        (order N k).choose t := by
      apply sum_le_sum
      intro t ht
      have h := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have hi : t+1 ∈ Moments.diag N k := by
        unfold order at h
        exact mem_Icc.mpr (by omega)
      apply (mass_C_mul _ _).trans
      rw [mul_assoc]
      exact mul_le_mul (hf _ hi) (basis_mass hk h) (mass_nonneg _)
        ((abs_nonneg _).trans (hf _ hi))
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

end TriangleMoments.LagInterpolation
end
