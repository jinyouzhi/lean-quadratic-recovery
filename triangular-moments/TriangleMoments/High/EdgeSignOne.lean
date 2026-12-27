import TriangleMoments.High.Mesh

/-!
The first edge is a single central cardinal polynomial. Its parity
depends only on the grid length, and its magnitude is on the full scale.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

theorem edge_target_one {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    edgeTarget N 1 (t+1) = if t = N/2-1 then polarity N else 0 := by
  unfold edgeTarget polarity
  simp only [Nat.even_iff]
  split_ifs <;> first | omega | norm_num

theorem edge_value_one {N : ℕ} (hN : 2 ≤ N) :
    edgeSign N * edgeValue N 1 =
      (-1:ℝ)^(N/2-1) * (cardinalStep (N-2) (N/2-1)).eval (-(N:ℝ)) := by
  have hm : N/2-1 ∈ range (N-1) := mem_range.mpr (by omega)
  have hs : polarity N * polarity N = 1 := by unfold polarity; split <;> norm_num
  rw [edgeSign, edgeValue, edgePoly, mesh, sum_eq_single_of_mem (N/2-1) hm]
  · rw [edge_target_one hN, ite_eq_left rfl, eval_mul, eval_C, mul_mul_mul_comm, hs,
        one_mul, show N-1-1 = N-2 by omega]
  · intro i _ hi
    rw [edge_target_one hN, ite_eq_right hi, map_zero, zero_mul]

private lemma edge_choose_ratio {N : ℕ} (hN : 2 ≤ N) :
    (2*N-1).choose (N-1) ≤ 3 * (2*N-2).choose (N-2) := by
  have he := Nat.add_one_mul_choose_eq (2*N-2) (N-2)
  rw [show 2*N-2+1 = 2*N-1 by omega, show N-2+1 = N-1 by omega] at he
  apply (Nat.mul_le_mul_right_iff (show 0 < N-1 by omega)).mp
  rw [← he]
  exact (Nat.mul_le_mul_right _ (show 2*N-1 ≤ 3*(N-1) by omega)).trans_eq (by ring)

theorem edge_one_384 {N : ℕ} (hN : 3 ≤ N) :
    meshScale N ≤ 384 * (edgeSign N * edgeValue N 1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : ((2*N-1).choose (N-1):ℝ) ≤ 3 * ((2*N-2).choose (N-2):ℝ) := by
    exact_mod_cast edge_choose_ratio (N:=N) (by omega)
  have hs := cardinalStep_negative (show N/2-1 ≤ N-2 by omega) N
  rw [show N+(N-2) = 2*N-2 by omega] at hs
  rw [meshScale, edge_value_one (by omega), div_le_iff₀ hn]
  calc
    _ ≤ 128*(N:ℝ)*((N-2).choose (N/2-1):ℝ)*((2*N-1).choose (N-1):ℝ) :=
      central_product_lower hN
    _ ≤ 128*(N:ℝ)*((N-2).choose (N/2-1):ℝ)*(3*((2*N-2).choose (N-2):ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 384 * (((N-2).choose (N/2-1):ℝ)*((2*N-2).choose (N-2):ℝ)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hn.le

theorem edge_one {N : ℕ} (hN : 128 ≤ N) :
    meshScale N ≤ 512 * (edgeSign N * edgeValue N 1) := by
  have hs := edge_one_384 (N:=N) (by omega)
  have hp : 0 ≤ meshScale N := by unfold meshScale; positivity
  linarith only [hp,hs]

end TriangleMoments.LagInterpolation
end
