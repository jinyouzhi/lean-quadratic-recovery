import TriangleMoments.High.MeshClose
import TriangleMoments.High.TwoShift

/-! Verification of the two-point estimates at the scale forced by
actual rounded observations. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

variable {N k s : ℕ} {P : Filters} {ρ : ℝ}

def meshAllowance (N : ℕ) (ρ : ℝ) := 64*ρ + 4*(meshScale N/N)

theorem mesh_allowance_le (hN : 128 ≤ N) (hr : 0 ≤ ρ) : 32*ρ ≤ meshAllowance N ρ := by
  unfold meshAllowance
  linarith [div_nonneg (mesh_scale_pos (by omega : 0 < N)).le (Nat.cast_nonneg (α:=ℝ) N)]

theorem mesh_h_size (hN : 128 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) (k : ℕ) (hk : k ≤ N/32+3) (s : ℕ) (hs : s ≤ 2) :
    |meshU N (meshData N P) k s + meshV N (meshData N P) k s| ≤
      ((k:ℝ)+1)*N*meshAllowance N ρ := by
  have hn : (128:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hcl := mesh_close hN hp hr hb hk (by omega : s ≤ N)
  have he := edge_mesh_bound (by omega : k < N) (by omega : s ≤ N)
  have hnB := mesh_scale_pos (by omega : 0 < N)
  have hx (v w : ℝ) : |v| ≤ |v-w|+|w| := by
    simpa only [sub_add_cancel] using abs_add_le (v-w) w
  apply (hx _ (edgeSign N*(edgePoly N k).eval (-(N:ℝ)+s))).trans
  rw [abs_mul,abs_edgeSign,one_mul]
  apply (add_le_add hcl he).trans
  rw [meshAllowance,mul_assoc,mul_add,← mul_assoc _ 4,mul_comm (N:ℝ) 4,mul_assoc 4,
    mul_div_cancel₀ _ hn₀.ne']
  have hk₀ : 0 ≤ (k:ℝ) := by positivity
  have ht : 32*ρ ≤ (N:ℝ)*(64*ρ) := by nlinarith
  nlinarith [mul_nonneg hk₀ (show 0 ≤ (N:ℝ)*(64*ρ) by positivity)]

private lemma tilt_error {a b x y M D : ℝ}
    (ha : |a-x| ≤ M) (hb : |b-y| ≤ M) (hd : |x-y/2| ≤ D) :
    |a-b/2| ≤ 3*M/2+D := by
  rw [abs_le] at *
  constructor <;> linarith

theorem mesh_h_tilt (hN : 128 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) (k : ℕ) (hk : k ≤ N/32+3) (s : ℕ) (hs : s ≤ 1) :
    |meshU N (meshData N P) k (s+1) + meshV N (meshData N P) k (s+1) -
      (meshU N (meshData N P) k s + meshV N (meshData N P) k s)/2| ≤
          ((k:ℝ)+1)^2*meshAllowance N ρ := by
  have h := edge_mesh_tilt hN (by omega : k < N) hs
  apply le_trans (tilt_error (mesh_close hN hp hr hb hk (by omega : s+1 ≤ N))
    (mesh_close hN hp hr hb hk (by omega : s ≤ N))
    (by rw [mul_div_assoc,← mul_sub,abs_mul,abs_edgeSign,one_mul]; exact h :
      _ ≤ (k:ℝ)*(((k:ℝ)+3)*meshScale N/N)))
  have hk' : (k:ℝ)+1 ≥ 1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hd : 0 ≤ meshScale N/N := by unfold meshScale; positivity
  rw [meshAllowance,mul_add]
  apply add_le_add
  · nlinarith [mul_le_mul_of_nonneg_right
      (one_le_pow₀ hk' (n:=2)) hr]
  · rw [mul_div_assoc]
    have hc : (k:ℝ)*(k+3) ≤ ((k:ℝ)+1)^2*4 := by nlinarith
    exact (le_of_eq (mul_assoc _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right hc hd).trans_eq (mul_assoc _ _ _))

theorem mesh_u_control (hN : 128 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) (k : ℕ) (hk : k ≤ N/32) :
    |meshU N (meshData N P) k 0| ≤ (10:ℝ)^8*((k:ℝ)+1)^4*N*meshAllowance N ρ ∧
    ∀ s ≤ N/32, |meshU N (meshData N P) k (s+1) - meshU N (meshData N P) k s/2| ≤
      (10:ℝ)^8*((k:ℝ)+s+1)^4*meshAllowance N ρ := by
  have hle := mesh_allowance_le hN hr
  exact twoShift_U hN (by linarith : 0 ≤ meshAllowance N ρ)
    _ _ (mesh_shift_U hN (meshData N P)) (mesh_shift_V hN (meshData N P))
    (mesh_h_size hN hp hr hb) (mesh_h_tilt hN hp hr hb)
    (fun s hs => (mesh_zero_row hN hp hb (by omega : s ≤ N)).trans (by linarith)) k hk

end TriangleMoments.LagInterpolation
end
