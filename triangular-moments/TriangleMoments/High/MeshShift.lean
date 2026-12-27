import TriangleMoments.High.MeshRoots
import TriangleMoments.High.TwoShiftRatio

/-! Removing either end of a grid produces a polynomial with
consecutive roots. Both recurrences use the same ratios. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

def meshU (N : ℕ) (f : ℕ → ℝ) (k s : ℕ) :=
  (mesh (N-k) f).eval (-(N:ℝ)+s)

def meshV (N : ℕ) (f : ℕ → ℝ) (k s : ℕ) :=
  (mesh (N-k) (fun i => f (i+k))).eval (-(N:ℝ)+s)

variable {N k s : ℕ}

private lemma mesh_shift (hN : 128 ≤ N) (hk : k ≤ N/32+1) (hs : s ≤ N/32+1)
    (p : ℝ[X]) (hp : p.natDegree < N-k)
    (he : ∀ i ∈ Icc 1 (N-(k+1)), p.eval (i:ℝ) = 0) :
    p.eval (-(N:ℝ)+↑(s+1:ℕ)) = shiftRatio N k s * p.eval (-(N:ℝ)+s) := by
  have h := mesh_roots (by omega) (by omega) he (-(N:ℝ)+s)
  have hd : 0 < 2*(N:ℝ)-k-1-s := by
    have hlt : (k:ℝ)+1+s < 2*N := by exact_mod_cast (show k+1+s < 2*N by omega)
    linarith
  rw [shiftRatio,div_mul_eq_mul_div,eq_div_iff hd.ne',Nat.cast_add,Nat.cast_one,← add_assoc]
  rw [Nat.cast_sub (by omega : k+1 ≤ N),Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

theorem mesh_shift_U (hN : 128 ≤ N) (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ N/32+1)
    (s : ℕ) (hs : s ≤ N/32+1) :
    meshU N f k (s+1) - meshU N f (k+1) (s+1) =
      shiftRatio N k s * (meshU N f k s - meshU N f (k+1) s) := by
  unfold meshU
  simp only [← eval_sub]
  apply mesh_shift hN hk hs
  · apply (natDegree_sub_le _ _).trans_lt
    exact max_lt (mesh_degree (by omega) _) ((mesh_degree (by omega) _).trans_le (by omega))
  intro i hi
  have hi' : i ∈ Icc 1 (N-k) := by rw [mem_Icc] at hi ⊢; omega
  rw [eval_sub,mesh_eval _ hi',mesh_eval _ hi,sub_self]

theorem mesh_shift_V (hN : 128 ≤ N) (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ N/32+1)
    (s : ℕ) (hs : s ≤ N/32+1) :
    meshV N f k (s+2) - meshV N f (k+1) (s+1) =
      shiftRatio N k s * (meshV N f k (s+1) - meshV N f (k+1) s) := by
  let p := mesh (N-k) (fun i => f (i+k))
  let q := mesh (N-(k+1)) (fun i => f (i+(k+1)))
  have hd : (taylor 1 p-q).natDegree < N-k := by
    apply (natDegree_sub_le _ _).trans_lt
    rw [natDegree_taylor]
    exact max_lt (mesh_degree (by omega) _) ((mesh_degree (by omega) _).trans_le (by omega))
  have he (i : ℕ) (hi : i ∈ Icc 1 (N-(k+1))) :
      (taylor 1 p-q).eval (i:ℝ) = 0 := by
    have hi' : i+1 ∈ Icc 1 (N-k) := by rw [mem_Icc] at hi ⊢; omega
    rw [eval_sub,taylor_eval,← Nat.cast_succ,mesh_eval _ hi',mesh_eval _ hi]
    simp only [show i+1+k = i+(k+1) by omega,sub_self]
  have h := mesh_shift hN hk hs _ hd he
  simp only [eval_sub,taylor_eval,p,q] at h
  unfold meshV
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using h

end TriangleMoments.LagInterpolation
end
