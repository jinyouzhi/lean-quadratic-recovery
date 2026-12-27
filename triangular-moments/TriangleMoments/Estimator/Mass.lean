import TriangleMoments.Estimator.KernelBase

namespace TriangleMoments

/-! A coefficient bound for implementing a cut as a polynomial in
the measured normalized midpoint. -/
noncomputable section
namespace CutKernel
open Finset Polynomial Polynomial.Chebyshev
open scoped Classical

def mass (p : ℝ[X]) : ℝ := ∑ j ∈ p.support, |p.coeff j|

theorem mass_nonneg (p : ℝ[X]) : 0 ≤ mass p := sum_nonneg fun _ _ => abs_nonneg _

theorem mass_le (p : ℝ[X]) (s : Finset ℕ) : (∑ j ∈ s, |p.coeff j|) ≤ mass p := by
  apply le_trans (b:=∑ j ∈ s ∩ p.support, |p.coeff j|)
  · apply le_of_eq
    symm
    apply sum_subset inter_subset_left
    intro j hj hn
    have h : j ∉ p.support := fun h => hn (mem_inter.mpr ⟨hj,h⟩)
    rw [notMem_support_iff.mp h,abs_zero]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _

theorem mass_sub (p q : ℝ[X]) : mass (p-q) ≤ mass p + mass q := by
  unfold mass
  simp only [coeff_sub]
  apply (sum_le_sum fun i _ => abs_sub (p.coeff i) (q.coeff i)).trans
  rw [sum_add_distrib]
  exact add_le_add (mass_le p _) (mass_le q _)

theorem mass_sum {ι : Type} (s : Finset ι) (p : ι → ℝ[X]) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  unfold mass
  simp only [finsetSum_coeff]
  apply (sum_le_sum fun j _ => abs_sum_le_sum_abs (fun i => (p i).coeff j) s).trans
  rw [sum_comm]
  exact sum_le_sum fun i _ => mass_le (p i) _

theorem mass_C_mul (r : ℝ) (p : ℝ[X]) : mass (C r * p) ≤ |r| * mass p := by
  unfold mass
  simp only [coeff_C_mul,abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_le p _) (abs_nonneg _)

theorem mass_X_pow (p : ℝ[X]) (n : ℕ) : mass (p * X^n) ≤ mass p := by
  have hs : (p*X^n).support ⊆ p.support.image (fun j => j+n) := by
    intro j hj
    rw [mem_support_iff,coeff_mul_X_pow'] at hj
    split at hj
    · exact mem_image.mpr ⟨j-n,mem_support_iff.mpr hj,by omega⟩
    exact (hj rfl).elim
  unfold mass
  apply le_trans (b:=∑ j ∈ p.support.image (fun j => j+n), |(p*X^n).coeff j|)
  · exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  rw [sum_image (by intro i _ j _ e;dsimp at e;omega)]
  simp only [coeff_mul_X_pow,le_refl]

theorem mass_mul (p q : ℝ[X]) : mass (p*q) ≤ mass p * mass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow,Finset.sum_mul]
  apply (mass_sum _ _).trans
  rw [mass,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_right_comm]
  exact (mass_X_pow _ _).trans (mass_C_mul _ _)

theorem mass_X : mass X = 1 := by simp [mass]
theorem mass_one : mass 1 = 1 := by
  have h : (1:ℝ[X]).support = {0} := by
    ext i
    cases i <;> simp [mem_support_iff,Polynomial.coeff_one]
  rw [mass,h,Finset.sum_singleton]
  simp

theorem mass_pow (p : ℝ[X]) (n : ℕ) : mass (p^n) ≤ mass p ^ n := by
  induction n with
  | zero => simp [mass_one]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _))

theorem mass_divX (p : ℝ[X]) : mass p.divX ≤ mass p := by
  unfold mass
  simp only [coeff_divX]
  let s := p.divX.support.image fun j => j+1
  have h := mass_le p s
  unfold s at h
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)] at h
  exact h

theorem mass_T (n : ℕ) : mass (T ℝ n) ≤ 3^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mass_one]
  | one => norm_num [mass_X]
  | more n h₀ h₁ =>
    have hu : mass (2*X : ℝ[X]) ≤ 2 := by
      have h := mass_C_mul 2 X
      rw [map_ofNat,mass_X] at h
      norm_num at h
      exact h
    push_cast at h₁ ⊢
    rw [T_add_two]
    apply (mass_sub _ _).trans
    apply (add_le_add ((mass_mul _ _).trans (mul_le_mul hu h₁ (mass_nonneg _) (by norm_num))) h₀).trans
    rw [pow_succ,pow_add]
    linarith [show (0:ℝ) ≤ 3^n by positivity]

theorem mass_K (n : ℕ) : mass (K n) ≤ 3^(4*n) := by
  rw [K,Nat.mul_comm 4,pow_mul]
  apply (mass_pow _ _).trans
  exact pow_le_pow_left₀ (mass_nonneg _) ((mass_divX _).trans (mass_T _)) _

theorem degree_K {n : ℕ} (hn : 1 ≤ n) : (K n).natDegree+1 ≤ 4*n := by
  let p := T ℝ n
  have h : p.divX.natDegree ≤ n-1 := by
    by_cases he : p.divX = 0
    · simp [he]
    have hc : p.divX.coeff p.divX.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr he
    rw [coeff_divX] at hc
    have hd : p.natDegree = n := by simp [p,natDegree_T]
    have := le_natDegree_of_ne_zero hc
    omega
  have := natDegree_pow_le (p:=p.divX) (n:=4)
  change (p.divX^4).natDegree+1 ≤ _
  omega

end CutKernel
end

end TriangleMoments
