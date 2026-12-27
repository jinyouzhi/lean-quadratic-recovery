import TriangleMoments.High.Needle
import TriangleMoments.High.LinearGrid

/-! Approximate spike data can be made exact by subtracting a polynomial
whose values remain small throughout the extrapolation interval. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel

theorem correction_grid {N : ℕ} {ρ : ℝ} (hN : 4 ≤ N) (hr : 0 ≤ ρ)
    (f : ℕ → ℝ) (hf : ∀ i ∈ Icc 1 (N-1), |f i| ≤ ρ / (2*(N:ℝ))^N) :
    ∃ q : ℝ[X], q.natDegree < N ∧ (∀ i ∈ Icc 1 (N-1), q.eval (i:ℝ) = f i) ∧
      ∃ Q : ℝ[X], q = Q.comp (C (N:ℝ)⁻¹ * X) ∧ mass Q ≤ ρ := by
  have hn : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn₀ : 0 < N := by omega
  let F (i : ℕ) := if i ∈ Icc 1 (N-1) then f i else 0
  have hb (i : ℕ) (_hi : i ∈ Moments.diag N 0) : |F i| ≤ ρ / (2*(N:ℝ))^N := by
    unfold F
    split
    · exact hf i (by assumption)
    · rw [abs_zero]
      positivity
  have hcost : ((2*N).choose (order N 0):ℝ) * 2^(order N 0) ≤ (2*(N:ℝ))^N := by
    calc
      _ ≤ ((2:ℝ)^(2*N)) * 2^N := mul_le_mul
        (by exact_mod_cast Nat.choose_le_two_pow _ _)
        (pow_le_pow_right₀ (by norm_num) (by unfold order; omega)) (by positivity) (by positivity)
      _ = (8:ℝ)^N := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hm : mass (grid N 0 F) ≤ ρ := by
    apply (grid_mass hn₀ F hb).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ ρ / (2*(N:ℝ))^N)).trans_eq
      (div_mul_cancel₀ ρ (by positivity))
  refine ⟨(grid N 0 F).comp (C (N:ℝ)⁻¹ * X), ?_, ?_, ?_⟩
  · rw [natDegree_comp]
    apply Nat.lt_of_le_of_lt ((Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans_eq
      natDegree_X)).trans_eq (Nat.mul_one _))
    apply Nat.lt_of_le_of_lt (grid_order N 0 F)
    unfold order
    omega
  · intro i hi
    have hi' : i ∈ Moments.diag N 0 :=
      mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.sub_le N 1)⟩
    have hx : (N:ℝ)⁻¹ * i = Moments.midpoint N 0 i := by
      unfold Moments.midpoint
      push_cast
      ring
    rw [eval_comp, eval_mul, eval_C, eval_X, hx, grid_eval hn₀ hi' F]
    exact ite_eq_left hi
  · exact ⟨grid N 0 F, rfl, hm⟩

/-- Stability of two-point extrapolation for approximate central spike data. -/
theorem approximate_needle {N : ℕ} {ρ : ℝ} (hN : 32 ≤ N) (hr : 0 ≤ ρ)
    (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Icc 1 (N-1), |p.eval (i:ℝ) - (if i=N/2 then 1 else 0)| ≤ ρ / (2*(N:ℝ))^N) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      12*(N:ℝ) * (|p.eval (-(N:ℝ)+1)| + |p.eval (-(N:ℝ)+2)| + 2*ρ) := by
  obtain ⟨q, hq, hval, Q, hQ, hm⟩ := correction_grid (N:=N) (by omega) hr
    (fun i => p.eval (i:ℝ) - (if i=N/2 then 1 else 0)) he
  have hd : (p-q).natDegree < N := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq)
  have hv (i : ℕ) (hi : i ∈ Icc 1 (N-1)) :
      (p-q).eval (i:ℝ) = if i=N/2 then 1 else 0 := by
    rw [eval_sub, hval i hi, sub_sub_cancel]
  apply (needle_lower_twelve (by omega) (p-q) hd hv).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : 32 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx (x : ℝ) (hx' : |x| ≤ N) : |(p-q).eval x| ≤ |p.eval x| + ρ := by
    rw [eval_sub]
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    rw [hQ,eval_comp,eval_mul,eval_C,eval_X]
    have hn' : 0 < (N:ℝ) := by linarith
    apply (mass_eval _ ?_).trans hm
    rwa [← div_eq_inv_mul, abs_div, abs_of_pos hn', div_le_iff₀ hn', one_mul]
  exact (add_le_add (hx (-(N:ℝ)+1) (by rw [abs_le]; constructor <;> linarith))
    (hx (-(N:ℝ)+2) (by rw [abs_le]; constructor <;> linarith))).trans_eq (by ring)

end TriangleMoments.LagInterpolation
end
