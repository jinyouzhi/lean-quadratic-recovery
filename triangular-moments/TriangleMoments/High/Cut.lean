import TriangleMoments.High.CutOrder

/-! A cut through the middle of the lag uses only the first half of the
cardinal polynomials. Its alternating sum costs at most the final term,
rather than the sum of the separate costs of all selected nodes. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel
variable {N k t : ℕ}

namespace Step

private def signAt (t i : ℕ) := (-1:ℝ)^t * (-1:ℝ)^i

private lemma abs_signAt (t i : ℕ) : |signAt t i| = 1 := by
  simp [signAt, abs_mul,abs_pow]

private lemma signed (N k t i : ℕ) :
    signAt t i * (basis N k t).coeff i = (-1:ℝ)^i * (oriented N k t).coeff i := by
  rw [basis_eq,coeff_C_mul,signAt]
  have he : (-1:ℝ)^t * (-1:ℝ)^t = 1 := by rw [←mul_pow]; simp
  calc
    _ = ((-1:ℝ)^t * (-1:ℝ)^t) * ((-1:ℝ)^i * (oriented N k t).coeff i) := by ring
    _ = _ := by rw [he,one_mul]

private lemma signed_prefix (i : ℕ) (ht : 2*(t+1) ≤ N-k) :
    0 ≤ signAt t i * (∑ j ∈ range (t+1), basis N k j).coeff i ∧
    signAt t i * (∑ j ∈ range (t+1), basis N k j).coeff i ≤
      (-1:ℝ)^i * (oriented N k t).coeff i := by
  induction t with
  | zero =>
    rw [sum_range_one,signed]
    exact ⟨alt_oriented N k 0 i, le_rfl⟩
  | succ t ih =>
    have h := ih (by omega)
    have hc := alt_gap (N:=N) (k:=k) (t:=t) (by omega) i
    rw [coeff_sub,mul_sub] at hc
    have he : signAt (t+1) i = -signAt t i := by
      rw [signAt,signAt,pow_succ]
      ring
    have hr : signAt (t+1) i * (∑ j ∈ range (t+1+1), basis N k j).coeff i =
        (-1:ℝ)^i * (oriented N k (t+1)).coeff i -
        signAt t i * (∑ j ∈ range (t+1), basis N k j).coeff i := by
      rw [sum_range_succ,coeff_add,mul_add,signed,he]
      ring
    rw [hr]
    constructor <;> linarith only [h.1,h.2,hc]

/-- Coefficientwise dominance is stronger than the mass estimate. -/
theorem prefix_coeff (i : ℕ) (ht : 2*(t+1) ≤ N-k) :
    |(∑ j ∈ range (t+1), basis N k j).coeff i| ≤ |(basis N k t).coeff i| := by
  obtain ⟨hn,hu⟩ := signed_prefix i ht
  rw [←signed] at hu
  have h := abs_le.mpr ⟨(neg_nonpos.mpr (hn.trans hu)).trans hn,hu⟩
  simpa only [abs_mul,abs_signAt,one_mul] using
    (h.trans (le_abs_self _))

theorem prefix_mass (ht : 2*(t+1) ≤ N-k) :
    mass (∑ j ∈ range (t+1), basis N k j) ≤ mass (basis N k t) := by
  unfold mass
  exact (sum_le_sum fun i _ => prefix_coeff i ht).trans (mass_le _ _)

end Step

/-- On lag k, the triangle selects exactly the first ⌊(N-k)/2⌋ nodes. -/
theorem cut_grid (N k : ℕ) :
    grid N k (fun i => if 2*i+k ≤ N then 1 else 0) =
      ∑ t ∈ range ((N-k)/2), basis N k t := by
  have he : (range (order N k+1)).filter (fun t => 2*(t+1)+k ≤ N) =
      range ((N-k)/2) := by
    ext t
    simp only [mem_filter,mem_range,order]
    omega
  rw [grid,←he,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp

/-- For the triangular statistic, a single binomial coefficient suffices
in place of the full sum of coefficients from the order-th Pascal row. -/
theorem cut_mass (hk : k < N) :
    mass (grid N k (fun i => if 2*i+k ≤ N then 1 else 0)) ≤
      ((2*N).choose (order N k):ℝ) * (order N k).choose ((N-k)/2-1) := by
  rw [cut_grid]
  cases he : (N-k)/2 with
  | zero =>
    rw [sum_range_zero]
    simp [mass]
  | succ t =>
    rw [Nat.add_sub_cancel]
    exact (Step.prefix_mass (by omega : 2*(t+1) ≤ N-k)).trans
      (basis_mass hk (by unfold order; omega))

end TriangleMoments.LagInterpolation
end
