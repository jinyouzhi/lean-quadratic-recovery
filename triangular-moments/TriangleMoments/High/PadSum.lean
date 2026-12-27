import TriangleMoments.High.LagCost

/-! A binomial left-tail bound and its cost after summation over lags. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset

/-- Weight the lower third of the Pascal row by 2⁻ᵗ. Each full block
of three indices in the row length gains a factor 27/32. -/
theorem pad_tail {m r : ℕ} (hr : 3*r ≤ m) :
    (∑ t ∈ (range (m+1)).filter (fun t => 3*t < m), (m.choose t:ℝ)) ≤
      (7/8:ℝ)^r * 2^m := by
  let d := m/3
  let S := (range (m+1)).filter (fun t => 3*t < m)
  have h : (∑ t ∈ S, (m.choose t:ℝ)) ≤ (2:ℝ)^d*(1/2+1)^m := by
    rw [add_pow,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ range (m+1) from
      filter_subset _ _) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro t ht
    have ht' : t ≤ d := by
      have := (mem_filter.mp ht).2
      unfold d
      omega
    have hp : 1 ≤ (2:ℝ)^d*(1/2)^t := by
      calc
        1 = (2:ℝ)^t*(1/2)^t := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht')
          (by positivity)
    rw [one_pow,mul_one,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hp
  apply h.trans
  calc
    (2:ℝ)^d*(1/2+1)^m = (2^d*(3/4)^m)*2^m := by
      rw [mul_assoc,← mul_pow]
      norm_num
    _ ≤ (7/8:ℝ)^r * 2^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hd : (3/4:ℝ)^m ≤ (3/4:ℝ)^(3*d) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold d; omega)
      apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^d)).trans
      rw [pow_mul,← mul_pow]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)*(3/4)^3 ≤ 7/8) d).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold d; omega))

/-- With six indices per block, the gain can be taken as 4/5. -/
theorem pad_tail_strong {m r : ℕ} (hr : 6*r ≤ m) :
    (∑ t ∈ (range (m+1)).filter (fun t => 3*t < m), (m.choose t:ℝ)) ≤
      (4/5:ℝ)^r * 2^m := by
  apply (pad_tail (show 3*(2*r) ≤ m by omega)).trans
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (7/8:ℝ)^2 ≤ 4/5) r) (by positivity)

private lemma pad_sum_factor {N r : ℕ} (hr : 8*r ≤ N) {c : ℝ} (hc₀ : 1/2 ≤ c) :
    (∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k) *
      (if k < r then 2*c^r else 1)) ≤ 3*(4:ℝ)^N * (2:ℝ)^N * c^r := by
  have hc₁ : 0 < c := by linarith
  let w := fun k => ((2*N).choose (order N k):ℝ) * 2^(order N k)
  have hr' : r ≤ N := by omega
  have hc : (N.centralBinom:ℝ) ≤ 4^N := by exact_mod_cast Nat.centralBinom_le_four_pow N
  have hshort : (∑ k ∈ range r, w k) ≤ (4:ℝ)^N * 2^N := by
    apply le_trans _ ((total_cost N).trans _)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hr') (fun _ _ _ => by positivity)
    · apply (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
        (Nat.cast_nonneg (α:=ℝ) N.centralBinom)).trans
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hgeom : (∑ k ∈ range (N-r), (2:ℝ)^(order N (r+k))) ≤ 2^(N-r) := by
    have he (k : ℕ) : order N (r+k) = N-r-1-k := by unfold order; omega
    simp only [he]
    rw [sum_range_reflect (fun j => (2:ℝ)^j),geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    norm_num
  have hgap : (2:ℝ)^(N-r) ≤ 2^N*c^r := by
    have he : (2:ℝ)^N = 2^(N-r)*2^r := by rw [← pow_add,Nat.sub_add_cancel hr']
    rw [he,mul_assoc,← mul_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hlong : (∑ k ∈ range (N-r), w (r+k)) ≤ (4:ℝ)^N * 2^N * c^r := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hgeom.trans hgap) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_trans (by exact_mod_cast Nat.choose_le_centralBinom _ _) hc
  have hs : (∑ k ∈ range N, w k * (if k < r then 2*c^r else 1)) =
      (∑ k ∈ range r, w k)*(2*c^r) + ∑ k ∈ range (N-r), w (r+k) := by
    rw [show range N = range (r+(N-r)) by rw [Nat.add_sub_of_le hr'],sum_range_add,sum_mul]
    congr 1
    · exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]
    exact sum_congr rfl fun k _ => by rw [ite_eq_right (by omega),mul_one]
  apply le_trans (le_of_eq hs)
  exact (add_le_add (mul_le_mul_of_nonneg_right hshort (by positivity)) hlong).trans_eq
    (by ring)

/-- The short lags gain the binomial tail factor. The remaining lags
already gain 2⁻ʳ from the geometric decrease in interpolation order. -/
theorem pad_sum {N r : ℕ} (hr : 8*r ≤ N) :
    (∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k) *
      (if k < r then 2*(7/8:ℝ)^r else 1)) ≤ 3*(4:ℝ)^N * (2:ℝ)^N * (7/8:ℝ)^r := by
  exact pad_sum_factor hr (by norm_num)

theorem pad_sum_strong {N r : ℕ} (hr : 8*r ≤ N) :
    (∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k) *
      (if k < r then 2*(4/5:ℝ)^r else 1)) ≤ 3*(4:ℝ)^N * (2:ℝ)^N * (4/5:ℝ)^r := by
  exact pad_sum_factor hr (by norm_num)

end TriangleMoments.LagInterpolation
end
