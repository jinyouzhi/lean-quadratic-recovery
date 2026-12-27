import TriangleMoments.High.LagSupport

/-!
At nonpositive integer arguments, the cardinal polynomial on nodes
1 through n+1 has a constant sign. Deleting one positive factor from
the n+1 numerator factors leaves a product no smaller than that of
the n smallest factors.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

private lemma normalized_product (m : ℕ) (w : ℕ → ℝ) :
    (∏ j ∈ range m, ((j:ℝ)+1)⁻¹ * w j) =
      (∏ j ∈ range m, w j) / m.factorial := by
  rw [prod_mul_distrib, prod_inv_distrib, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one, div_eq_inv_mul]

private lemma binomial_product {n t : ℕ} (ht : t ≤ n) (x : ℕ) :
    (∏ j ∈ range n, ((x:ℝ)+1+j)) / ((t.factorial:ℝ)*(n-t).factorial) =
      (n.choose t:ℝ)*(x+n).choose n := by
  have hprod : (∏ j ∈ range n, ((x:ℝ)+1+j)) = ((x+1).ascFactorial n:ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_eq_iff (by positivity)]
  have hc : (n.choose t:ℝ)*t.factorial*(n-t).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  rw [← hc]
  ring

/-- The cardinal polynomial for index t on the unit-spaced mesh 1,...,n+1. -/
def cardinalStep (n t : ℕ) : ℝ[X] :=
  (basis (n+1) 0 t).comp (C ((n:ℝ)+1)⁻¹ * X)

theorem cardinalStep_degree {n t : ℕ} (ht : t ≤ n) :
    (cardinalStep n t).natDegree ≤ n := by
  have h : order (n+1) 0 = n := by simp [order]
  have hf := basis_order (N:=n+1) (k:=0) (t:=t) (h.symm ▸ ht)
  rw [h] at hf
  rw [cardinalStep, natDegree_comp]
  exact (Nat.mul_le_mul hf ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans_eq
    (Nat.mul_one _)

theorem cardinalStep_eval {n u : ℕ} (hu : u ≤ n) (t : ℕ) :
    (cardinalStep n t).eval ((u:ℝ)+1) = if u=t then 1 else 0 := by
  have he := basis_eval (N:=n+1) (k:=0) (u:=u) (by omega) (by simpa [order]) t
  rw [cardinalStep, eval_comp, eval_mul, eval_C, eval_X]
  rw [show ((n:ℝ)+1)⁻¹*((u:ℝ)+1) = Moments.midpoint (n+1) 0 (u+1) by
    rw [Moments.midpoint]
    push_cast
    field_simp
    ring]
  exact he

theorem cardinalStep_negative {n t : ℕ} (ht : t ≤ n) (x : ℕ) :
    (n.choose t:ℝ)*(x+n).choose n ≤
      (-1:ℝ)^t * (cardinalStep n t).eval (-(x:ℝ)) := by
  let w (j : ℕ) : ℝ := (x:ℝ)+1+j
  have h1 : (-1:ℝ)^t *
      (∏ j ∈ range t, ((j:ℝ)+1)⁻¹ * (-(x:ℝ) - (1+((t:ℝ)-(j+1))))) =
      (∏ j ∈ range t, w j) / t.factorial := by
    calc
      _ = ∏ j ∈ range t, ((j:ℝ)+1)⁻¹ * w (t-1-j) := by
        rw [show (-1:ℝ)^t = ∏ _j ∈ range t, (-1:ℝ) by simp, ← prod_mul_distrib]
        refine prod_congr rfl fun j hj => ?_
        have hlt := mem_range.mp hj
        have he : ((t-1-j:ℕ):ℝ)+1+j=t := by exact_mod_cast (show t-1-j+1+j=t by omega)
        unfold w
        rw [show ((t-1-j:ℕ):ℝ) = t-1-j by linarith]
        ring
      _ = _ := by rw [normalized_product, prod_range_reflect w t]
  have h2 : (∏ j ∈ range (n-t), w (t+j)) / (n-t).factorial ≤
      (∏ j ∈ range (n-t), ((j:ℝ)+1)⁻¹ * ((1+((t:ℝ)+(j+1)))- -(x:ℝ))) := by
    rw [normalized_product]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply prod_le_prod₀ (fun j _ => by unfold w; positivity)
    intro j _
    unfold w
    push_cast
    linarith
  have h3 : 0 ≤ (∏ j ∈ range t, w j) / (t.factorial:ℝ) := by unfold w; positivity
  have he : ((n+1:ℕ):ℝ) * (((n:ℝ)+1)⁻¹ * -(x:ℝ)) = -(x:ℝ) := by
    push_cast
    field_simp
  have ho : order (n+1) 0 = n := by simp [order]
  have hx : offset 0 = 1 := by norm_num [offset]
  rw [cardinalStep, eval_comp]
  simp only [basis, eval_mul, eval_prod, eval_sub, eval_C, eval_X, he, hx, ho]
  rw [← mul_assoc, h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 h3)
  rw [div_mul_div_comm, ← prod_range_add w t (n-t), Nat.add_sub_of_le ht]
  exact (binomial_product ht x).symm.le

end TriangleMoments.LagInterpolation
end
