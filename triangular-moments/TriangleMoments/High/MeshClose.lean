import TriangleMoments.High.MeshResidual
import TriangleMoments.High.MeshProbe

/-! Unbiasedness is not assumed. On each early lag the balanced probes
control the nonconstant coefficients. The smallest node also controls
the remaining constant after subtracting a common offset. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

variable {N k s : ℕ} {P : Filters} {ρ : ℝ}

theorem mesh_common_offset (hN : 128 ≤ N) (hp : finiteOrders N P)
    (hr : 0 ≤ ρ) (hb : probeBounds N P ρ) (hk : k ≤ N/32+3) (hk0 : 0 < k)
    {x : ℝ} (hx : |x| ≤ 1) :
    |(P k).eval x - 2*(P 0).eval 0| ≤ 31*ρ := by
  have hn : (128:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0:ℝ) < N := by linarith
  have h0 := first_osc (by omega) hp (controlled_of_bounds hb)
  have ho := mesh_osc hN hp hb hk
  have he := mesh_probe hN hp hb hk hk0 1 (mem_Icc.mpr (by omega))
  have hzero : edgeTarget N k 1 = 0 := by
    unfold edgeTarget
    rw [ite_eq_left (by omega : 2*1 ≤ N),ite_eq_left (by omega : 2*(1+k) ≤ N),
      ite_eq_left (by omega : 1+(1+k) ≤ N)]
    norm_num
  rw [hzero,sub_zero,Nat.cast_one] at he
  have hs := abs_le.mp (he.trans (div_le_self hr
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*N) (n:=N))))
  have h1 : |(1:ℝ)/N| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hn₀]; linarith
  have h2 : |(↑(1+k:ℕ):ℝ)/N| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hn₀]
    exact_mod_cast (show 1+k ≤ N by omega)
  have h3 : |(N:ℝ)⁻¹*(1+k/2)| ≤ 1 := by
    rw [← div_eq_inv_mul,abs_of_nonneg (by positivity),div_le_one hn₀]
    have ht : (1:ℝ)+k ≤ N := by exact_mod_cast (show 1+k ≤ N by omega)
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hu := abs_le.mp (osc_eval (P 0) h1 (show |(0:ℝ)| ≤ 1 by norm_num))
  have hv := abs_le.mp (osc_eval (P 0) h2 (show |(0:ℝ)| ≤ 1 by norm_num))
  have hw := abs_le.mp (osc_eval (P k) hx h3)
  rw [abs_le]
  constructor <;> linarith only [hu,hv,hw,h0,ho,hs]

theorem mesh_zero_edge (N : ℕ) : edgePoly N 0 = 0 := by
  have he (i : ℕ) : edgeTarget N 0 i = 0 := by
    unfold edgeTarget
    rw [Nat.add_zero,two_mul i]
    ring
  simp [edgePoly,mesh,he]

theorem mesh_close (hN : 128 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) (hk : k ≤ N/32+3) (hs : s ≤ N) :
    |meshU N (meshData N P) k s + meshV N (meshData N P) k s -
      edgeSign N * (edgePoly N k).eval (-(N:ℝ)+s)| ≤ 32*ρ := by
  by_cases h0 : k = 0
  · subst k
    have he : meshV N (meshData N P) 0 s = meshU N (meshData N P) 0 s := rfl
    rw [he,mesh_zero_edge,eval_zero,mul_zero,sub_zero]
    have hx := mesh_zero_row hN hp hb hs
    exact (abs_add_le _ _).trans (by linarith)
  have hlt : k < N := by omega
  have ho := mesh_common_offset hN hp hr hb hk (Nat.pos_of_ne_zero h0) (mesh_point hlt hs)
  have he := mesh_error_cost hN hr hlt hs (meshError N P k)
    (mesh_probe hN hp hb hk (Nat.pos_of_ne_zero h0))
  rw [meshU,meshV,mesh_decompose hp hlt,← mul_sub,abs_mul,abs_edgeSign,one_mul]
  rw [add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans (by linarith only [ho,he])

end TriangleMoments.LagInterpolation
end
