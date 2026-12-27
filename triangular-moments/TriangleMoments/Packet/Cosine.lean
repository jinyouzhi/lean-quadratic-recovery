import TriangleMoments.Packet.CosineMass

/-! Quadratic estimates for the cosine matrix and its transpose. -/

noncomputable section
namespace TriangleMoments.Packet
open Finset

variable {H : ℕ}

/-- A real linear combination of the rows has the diagonal quadratic form. -/
theorem sum_rows_sq (hH : 1 ≤ H) (c : ℕ → ℝ) :
    (∑ j ∈ nodes H, (∑ l ∈ band H, c l * row H l j)^2) =
      ∑ l ∈ band H, c l ^ 2 * variance H l := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  calc
    _ = ∑ k ∈ band H, (c l * c k) * ∑ j ∈ nodes H, row H l j * row H k j := by
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_eq_single_of_mem l hl]
      · simp only [variance, sq]
      intro k hk hne
      rw [row_ortho hH hl hk hne.symm, mul_zero]

theorem sum_rows_sq_le (hH : 1 ≤ H) (c : ℕ → ℝ) :
    (∑ j ∈ nodes H, (∑ l ∈ band H, c l * row H l j)^2) ≤
      36 * ∑ l ∈ band H, c l ^ 2 := by
  rw [sum_rows_sq hH, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (variance_le hH hl) (sq_nonneg _)

/-- The transpose estimate holds for arbitrary real inputs on the nodes. -/
theorem coeff_energy (hH : 1 ≤ H) (ε : ℕ → ℝ) :
    (∑ l ∈ band H, (coeff H ε l)^2) ≤ 36 * ∑ j ∈ nodes H, ε j ^ 2 := by
  let c := coeff H ε
  let v := fun j => ∑ l ∈ band H, c l * row H l j
  have hv : (∑ j ∈ nodes H, v j * ε j) = ∑ l ∈ band H, c l ^ 2 := by
    simp only [v, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [mul_assoc, ← mul_sum]
    exact (sq (c l)).symm
  have he := sum_mul_sq_le_sq_mul_sq (nodes H) v ε
  rw [hv] at he
  have hp : 0 ≤ ∑ j ∈ nodes H, ε j^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hu := he.trans (mul_le_mul_of_nonneg_right (sum_rows_sq_le hH c) hp)
  change (∑ l ∈ band H, c l ^ 2) ≤ _
  by_cases h : 0 < ∑ l ∈ band H, c l ^ 2
  · apply le_of_mul_le_mul_left _ h
    rw [sq] at hu
    exact hu.trans_eq (by ring)
  exact (le_of_not_gt h).trans (by positivity)

/-- Uniform bound on the squared amplitudes produced by a sign vector. -/
theorem coeff_sq (hH : 1 ≤ H) {ε : ℕ → ℝ} (hε : ∀ j, |ε j|=1) :
    (∑ l ∈ band H, (coeff H ε l)^2) ≤ 288*(H:ℝ) := by
  apply (coeff_energy hH ε).trans_eq
  have hs (j : ℕ) : ε j ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
  simp only [hs, sum_const, nodes, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast
  ring

end TriangleMoments.Packet
end
