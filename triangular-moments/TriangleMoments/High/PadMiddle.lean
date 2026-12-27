import TriangleMoments.High.CutCost

/-! Geometric gains for a cut stopping early in a Pascal row and
for the middle coefficients at the remaining lags. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset

private lemma early_step {m j : ℕ} (hj : 5*(j+1) ≤ 2*m) :
    (m.choose j:ℝ) ≤ (4/5:ℝ)*m.choose (j+1) := by
  have he : (m.choose (j+1):ℝ)*((j:ℝ)+1) = (m.choose j:ℝ)*((m-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  have h : 5*((j:ℝ)+1) ≤ 4*((m-j:ℕ):ℝ) := by
    exact_mod_cast (show 5*(j+1) ≤ 4*(m-j) by omega)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (j:ℝ)+1)).mp
  rw [mul_assoc (4/5:ℝ),he]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (m.choose j))]

/-- From the first third, r steps still leave the index at or below
two fifths of the row. Each step gives a uniform geometric gain. -/
theorem early_choose {m r t : ℕ} (hr : 15*r ≤ m) (ht : 3*t < m) :
    (m.choose t:ℝ) ≤ (4/5:ℝ)^r * middle m := by
  have h : (m.choose t:ℝ) ≤ (4/5:ℝ)^r * m.choose (t+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      apply (ih (by omega)).trans
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (early_step (by omega)) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left
    (by unfold middle; exact_mod_cast Nat.choose_le_middle (t+r) m) (by positivity))

private lemma middle_decay (n : ℕ) : middle (n+1) ≤ (4/5:ℝ)*middle (n+2) := by
  have h : middle (n+1) ≤ 2*middle n := by
    cases n with
    | zero => norm_num [middle]
    | succ j =>
      unfold middle
      rw [show (j+1+1)/2 = j/2+1 by omega,Nat.choose_succ_succ',two_mul,Nat.cast_add]
      exact add_le_add (by exact_mod_cast Nat.choose_le_middle _ _)
        (by exact_mod_cast Nat.choose_le_middle _ _)
  have hn : 0 ≤ middle n := by unfold middle; positivity
  linarith only [h,hn,middle_step n]

private lemma middle_decay_pow (n r : ℕ) :
    middle (n+1) ≤ (4/5:ℝ)^r * middle (n+r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply ih.trans
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (middle_decay (n+r)) (by positivity)

/-- Keep the middle coefficient in both parts of the lag sum, so
the two central binomial factors absorb the entire prefactor N. -/
theorem pad_middle_sum {N r : ℕ} (hN : 16 ≤ N) (hr : 16*r ≤ N) :
    (N:ℝ) * (∑ k ∈ range N, (((2*N).choose (order N k):ℝ)*middle (order N k)) *
      (if k < r then 2*(4/5:ℝ)^r else 1)) ≤ 3*(4/5:ℝ)^r*8^N := by
  let w := fun k => ((2*N).choose (order N k):ℝ)*middle (order N k)
  have hr' : r ≤ N := by omega
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hblock (c : ℕ) : (∑ k ∈ range (N-c), w (c+k)) ≤
      (N.centralBinom:ℝ)*middle (N-c+1) := by
    have hs : (∑ k ∈ range (N-c), middle (order N (c+k))) ≤ middle (N-c+1) := by
      simp only [show ∀ k, order N (c+k) = N-c-1-k by intro k; unfold order; omega]
      rw [sum_range_reflect]
      exact middle_sum (N-c)
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) N.centralBinom))
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom _ _)
      (by unfold middle; positivity)
  have hshort : (∑ k ∈ range r, w k) ≤ (N.centralBinom:ℝ)*middle (N+1) := by
    apply le_trans _ (show (∑ k ∈ range N, w k) ≤ _ from by simpa using hblock 0)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hr') (fun _ _ _ => by
      unfold w middle
      positivity)
  have hlong : (∑ k ∈ range (N-r), w (r+k)) ≤
      (N.centralBinom:ℝ)*((4/5:ℝ)^r * middle (N+1)) := by
    apply (hblock r).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.sub_add_cancel hr'] using middle_decay_pow (N-r) r
  have hs : (∑ k ∈ range N, w k * (if k < r then 2*(4/5:ℝ)^r else 1)) =
      (∑ k ∈ range r, w k)*(2*(4/5:ℝ)^r) + ∑ k ∈ range (N-r), w (r+k) := by
    rw [show range N = range (r+(N-r)) by rw [Nat.add_sub_of_le hr'],sum_range_add,sum_mul]
    congr 1
    · exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]
    exact sum_congr rfl fun k _ => by rw [ite_eq_right (by omega),mul_one]
  have hb := (le_of_eq hs).trans
    (add_le_add (mul_le_mul_of_nonneg_right hshort (by positivity)) hlong)
  apply (mul_le_mul_of_nonneg_left hb hn.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (middle_product N)
    (by positivity : 0 ≤ 3*(4/5:ℝ)^r))
  exact le_of_eq (by ring)

end TriangleMoments.LagInterpolation
end
