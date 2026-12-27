import TriangleMoments.High.Cut
import TriangleMoments.High.Central

/-! Summing the costs over all lags for the triangular cut. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset CutKernel

def middle (n : ℕ) : ℝ := n.choose (n/2)

/-- Pascal's identity bounds the sum of two successive middle terms
by the next one, regardless of the parity of the row. -/
lemma middle_step (n : ℕ) : middle (n+1) + middle n ≤ middle (n+2) := by
  unfold middle
  rw [show (n+2)/2 = n/2+1 by omega, Nat.choose_succ_succ' (n+1) (n/2)]
  push_cast
  rcases (show (n+1)/2 = n/2 ∨ (n+1)/2 = n/2+1 by omega) with h|h
  · rw [h,Nat.choose_succ_succ' n (n/2)]
    push_cast
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  rw [h,add_comm]
  exact add_le_add (by exact_mod_cast Nat.choose_le_succ n (n/2)) le_rfl

lemma middle_sum (N : ℕ) : (∑ n ∈ range N, middle n) ≤ middle (N+1) := by
  induction N with
  | zero => simp [middle]
  | succ N ih =>
    rw [sum_range_succ]
    exact (add_le_add ih le_rfl).trans (middle_step N)

private lemma middle_even (n : ℕ) : middle (2*n) = (n.centralBinom:ℝ) := by
  simp [middle,Nat.centralBinom]

private lemma middle_odd (n : ℕ) : middle (2*n+1) ≤ 2*(n.centralBinom:ℝ) := by
  apply le_trans _ (show (n.centralBinom:ℝ)+n.centralBinom ≤ 2*(n.centralBinom:ℝ) by
    rw [two_mul])
  cases n with
  | zero => norm_num [middle,Nat.centralBinom]
  | succ k =>
    unfold middle
    rw [show (2*(k+1)+1)/2 = k+1 by omega,Nat.choose_succ_succ']
    push_cast
    exact add_le_add (by exact_mod_cast Nat.choose_le_centralBinom _ _)
      (by exact_mod_cast Nat.choose_le_centralBinom _ _)

private lemma middle_scaled (N : ℕ) :
    3*(N:ℝ)*middle (N+1)^2 ≤ 8*((2:ℝ)^N)^2 := by
  obtain ⟨n,h|h⟩ : ∃ n : ℕ, N = 2*n ∨ N+1 = 2*n := by
    by_cases he : N = 2*(N/2)
    · exact ⟨N/2,Or.inl he⟩
    exact ⟨N/2+1,Or.inr (by omega)⟩
  · rw [h,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    push_cast
    have hm := pow_le_pow_left₀ (by unfold middle; positivity) (middle_odd n) 2
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*((2:ℝ)*n))).trans
    linarith only [central_square n,sq_nonneg (n.centralBinom:ℝ)]
  have he : (4:ℝ)^n = 2*(2:ℝ)^N := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← h,pow_succ,mul_comm]
  have hn : (N:ℝ)+1 = 2*(n:ℝ) := by exact_mod_cast h
  have hc := central_square n
  rw [he] at hc
  rw [h,middle_even]
  linarith only [hc,sq_nonneg (n.centralBinom:ℝ),
    congrArg (fun t : ℝ => t*(n.centralBinom:ℝ)^2) hn]

lemma middle_product (N : ℕ) :
    (N:ℝ)*N.centralBinom*middle (N+1) ≤ (8:ℝ)^N := by
  have hm := middle_scaled N
  have hc := central_square N
  have hp := mul_le_mul hc hm (by positivity) (sq_nonneg _)
  rw [show (8:ℝ)=4*2 by norm_num,mul_pow]
  have h₀ : 0 ≤ middle (N+1) := by unfold middle; positivity
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  linarith only [hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N)
    (sq_nonneg ((N.centralBinom:ℝ)*middle (N+1))),sq_nonneg ((4:ℝ)^N*2^N)]

/-- Uniform constant one after the factor N from the lag bound. -/
theorem cut_total_cost_one (N : ℕ) :
    (N:ℝ) * (∑ k ∈ range N, mass (grid N k (fun i => if 2*i+k ≤ N then 1 else 0))) ≤
      (8:ℝ)^N := by
  apply le_trans _ (middle_product N)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : (∑ k ∈ range N, middle (order N k)) ≤ middle (N+1) := by
    simp only [show ∀ k, order N k = N-1-k by intro k; unfold order; omega]
    rw [sum_range_reflect]
    exact middle_sum N
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N.centralBinom:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  apply (cut_mass (mem_range.mp hk)).trans
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom _ _)
    (by unfold middle; exact_mod_cast Nat.choose_le_middle _ _) (by positivity) (by positivity)

theorem cut_total_cost {N : ℕ} (_hN : 3 ≤ N) :
    (N:ℝ) * (∑ k ∈ range N, mass (grid N k (fun i => if 2*i+k ≤ N then 1 else 0))) ≤
      4*(8:ℝ)^N :=
  (cut_total_cost_one N).trans (by linarith [show 0 < (8:ℝ)^N by positivity])

end TriangleMoments.LagInterpolation
end
