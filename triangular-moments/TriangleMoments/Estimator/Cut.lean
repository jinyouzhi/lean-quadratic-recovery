import TriangleMoments.Estimator.Mass

namespace TriangleMoments

/-! Integrate the normalized kernel in the power basis. -/
noncomputable section
namespace CutKernel
open Polynomial Finset
open scoped Classical

def cut (n : ℕ) : ℝ[X] :=
  ∑ j ∈ (K n).support,
    C ((K n).coeff j / (j+1:ℝ) / Z n) * (1-(C 2 * X - 1)^(j+1))

theorem eval_cut (n : ℕ) (x : ℝ) :
    (cut n).eval x = ∫ u in (2*x-1)..1, density n u := by
  have h (u : ℝ) : (K n).eval u = ∑ j ∈ (K n).support, (K n).coeff j * u^j := by
    rw [eval_eq_sum,Polynomial.sum]
  simp only [cut,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_one,eval_pow,
    eval_X,density,h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum,Finset.sum_div]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,integral_pow,one_pow]
    ring
  · intro i _
    exact (continuous_const.mul (continuous_id'.pow _)).intervalIntegrable _ _

theorem mass_cut {n : ℕ} (hn : 1 ≤ n) (hz : (n:ℝ)^3/16 ≤ Z n) :
    mass (cut n) ≤ 32*3^(8*n) := by
  have hZ : 1/16 ≤ Z n := by
    have h : (1:ℝ)^3 ≤ (n:ℝ)^3 := by gcongr;exact_mod_cast hn
    linarith
  have hZ' : 0 < Z n := by linarith
  have hQ : mass (C 2 * X - 1) ≤ 3 := by
    apply (mass_sub _ _).trans
    apply (add_le_add_left (mass_C_mul _ _) _).trans
    rw [mass_X,mass_one]
    norm_num
  have hB : (1:ℝ) ≤ 3^(4*n) := one_le_pow₀ (by norm_num)
  unfold cut
  apply (mass_sum _ _).trans
  calc
    _ ≤ ∑ j ∈ (K n).support, |(K n).coeff j| *(32*3^(4*n)) := by
      apply sum_le_sum
      intro j hj
      have hj' := (Nat.succ_le_succ (le_natDegree_of_ne_zero (mem_support_iff.mp hj))).trans
        (degree_K hn)
      have h1 : |(K n).coeff j / (j+1:ℝ) / Z n| ≤ |(K n).coeff j| *16 := by
        rw [abs_div,abs_div,abs_of_pos hZ',abs_of_pos (by positivity : 0 < (j+1:ℝ))]
        rw [div_le_iff₀ hZ']
        apply le_trans (b:=|(K n).coeff j|)
        · exact div_le_self (abs_nonneg _) (by simp)
        linarith only [mul_le_mul_of_nonneg_left hZ (abs_nonneg ((K n).coeff j))]
      have h2 : mass (1-(C 2 * X - 1)^(j+1)) ≤ 2*3^(4*n) := by
        apply (mass_sub _ _).trans
        rw [mass_one]
        have hb : mass ((C 2*X-1)^(j+1)) ≤ 3^(4*n) :=
          (mass_pow _ _).trans ((pow_le_pow_left₀ (mass_nonneg _) hQ _).trans
            (pow_le_pow_right₀ (by norm_num) hj'))
        linarith only [hB,hb]
      apply (mass_C_mul _ _).trans
      exact (mul_le_mul h1 h2 (mass_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply (mul_le_mul_of_nonneg_right (mass_K n) (by positivity : (0:ℝ) ≤ 32*3^(4*n))).trans
      rw [show 8*n = 4*n+4*n by omega,pow_add]
      exact le_of_eq (by ring)

end CutKernel
end

end TriangleMoments
