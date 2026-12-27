import TriangleMoments.High.MeshTilt
import TriangleMoments.High.MeshShift

/-! Comparing the two endpoint interpolants to the exact target.
The constant terms of the lag polynomials have a common gauge on
balanced probes. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

variable {N k s : ℕ} {P : Filters} {ρ : ℝ}

def meshData (N : ℕ) (P : Filters) (i : ℕ) : ℝ :=
  edgeSign N * ((P 0).eval ((i:ℝ)/N) - (P 0).eval 0)

def meshError (N : ℕ) (P : Filters) (k i : ℕ) : ℝ :=
  (P 0).eval ((i:ℝ)/N) + (P 0).eval (↑(i+k:ℕ)/(N:ℝ)) -
    (P k).eval ((N:ℝ)⁻¹*((i:ℝ)+k/2)) - edgeTarget N k i

theorem abs_edgeSign (N : ℕ) : |edgeSign N| = 1 := by
  rw [edgeSign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,polarity]
  split <;> norm_num

theorem mesh_error_cost (hN : 128 ≤ N) (hr : 0 ≤ ρ) (hk : k < N)
    (hs : s ≤ N) (e : ℕ → ℝ)
    (he : ∀ i ∈ Icc 1 (N-k), |e i| ≤ ρ/(2*(N:ℝ))^N) :
    |(mesh (N-k) e).eval (-(N:ℝ)+s)| ≤ ρ := by
  have hn : (128:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hw : (∑ t ∈ range (N-k), |e (t+1)|) ≤ N*(ρ/(2*(N:ℝ))^N) := by
    apply (sum_le_sum (g:=fun _ => ρ/(2*(N:ℝ))^N) (fun i hi => he (i+1)
      (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩))).trans
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) (by positivity)
  apply (mesh_bound hk hs _).trans
  apply (mul_le_mul_of_nonneg_right hw (mesh_scale_pos (by omega : 0 < N)).le).trans
  rw [meshScale]
  calc
    _ = ρ*(8:ℝ)^N/(2*(N:ℝ))^N := by field_simp
    _ ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) hr

theorem mesh_zero_row (hN : 128 ≤ N) (hp : finiteOrders N P)
    (hb : probeBounds N P ρ) (hs : s ≤ N) :
    |meshU N (meshData N P) 0 s| ≤ 6*ρ := by
  have h0 := first_osc (by omega) hp (controlled_of_bounds hb)
  have hd : (P 0).natDegree < N := by simpa using hp 0 (by omega)
  have hn : 0 < N := by omega
  have he : mesh N (meshData N P) =
      C (edgeSign N) * ((P 0).comp (C (N:ℝ)⁻¹ * (X+C 0)) - C ((P 0).eval 0)) := by
    apply mesh_ext (mesh_degree hn _)
    · apply (natDegree_C_mul_le _ _).trans_lt
      apply (natDegree_sub_le _ _).trans_lt
      exact max_lt (mesh_affine_degree hd _ _) (by simpa)
    intro i hi
    rw [mesh_eval _ hi,meshData,eval_mul,eval_C,eval_sub,eval_C,eval_comp,eval_mul,
      eval_C,eval_add,eval_X,eval_C,add_zero,div_eq_inv_mul]
  rw [meshU,Nat.sub_zero,he,eval_mul,eval_C,eval_sub,eval_C,eval_comp,eval_mul,eval_C,
    eval_add,eval_X,eval_C,add_zero,abs_mul,abs_edgeSign,one_mul]
  have hx := mesh_point hn hs
  simp only [Nat.cast_zero,zero_div,add_zero] at hx
  exact (osc_eval _ hx (by norm_num)).trans (by linarith only [h0])

theorem mesh_decompose (hp : finiteOrders N P) (hk : k < N) (x : ℝ) :
    (mesh (N-k) (meshData N P)).eval x +
      (mesh (N-k) (fun i => meshData N P (i+k))).eval x =
    edgeSign N * ((edgePoly N k).eval x + ((P k).eval ((N:ℝ)⁻¹*(x+k/2)) -
      2*(P 0).eval 0) + (mesh (N-k) (meshError N P k)).eval x) := by
  let g := (P k).comp (C (N:ℝ)⁻¹ * (X+C ((k:ℝ)/2))) - C (2*(P 0).eval 0)
  have hn : 0 < N-k := by omega
  have hg : g.natDegree < N-k :=
    (natDegree_sub_le _ _).trans_lt
      (max_lt (mesh_affine_degree (hp k hk) _ _) (by rw [natDegree_C]; exact hn))
  have he : mesh (N-k) (meshData N P) + mesh (N-k) (fun i => meshData N P (i+k)) =
      C (edgeSign N) * (edgePoly N k + g + mesh (N-k) (meshError N P k)) := by
    apply mesh_ext (n:=N-k)
    · exact (natDegree_add_le _ _).trans_lt (max_lt (mesh_degree hn _) (mesh_degree hn _))
    · apply (natDegree_C_mul_le _ _).trans_lt
      apply (natDegree_add_le _ _).trans_lt
      exact max_lt ((natDegree_add_le _ _).trans_lt (max_lt (mesh_degree hn _) hg))
        (mesh_degree hn _)
    intro i hi
    simp only [edgePoly,g,eval_add,mesh_eval _ hi,eval_mul,eval_C,eval_sub,eval_comp,
      eval_X,meshData,meshError]
    ring
  rw [← eval_add,he]
  simp only [g,eval_mul,eval_C,eval_add,eval_sub,eval_comp,eval_X]

end TriangleMoments.LagInterpolation
end
