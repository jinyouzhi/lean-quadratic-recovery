import TriangleMoments.High.MixError
import TriangleMoments.High.MeshRoots

/-! Translate the data before interpolation. A single shift uses one
extra sample and a degree-lowering difference. Iterating the identity
gives the binomial formula for the shifted interpolation polynomial. -/

noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

private lemma mesh_one_shift {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (x : ℝ) :
    (mesh n (fun i => f (i+1))).eval x =
      (mesh n f).eval x + ((mesh (n+1) f).eval (x+1) - (mesh (n+1) f).eval x) := by
  have he : mesh n (fun i => f (i+1)) =
      mesh n f + (taylor 1 (mesh (n+1) f) - mesh (n+1) f) := by
    have hd := mesh_delta_degree hn (Nat.lt_succ_iff.mp
      (mesh_degree (by omega : 0 < n+1) f))
    apply mesh_ext (mesh_degree hn _)
      ((natDegree_add_le _ _).trans_lt (max_lt (mesh_degree hn f) hd))
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    have h₃ : i ∈ Icc 1 (n+1) := mem_Icc.mpr (by omega)
    have h₄ : i+1 ∈ Icc 1 (n+1) := mem_Icc.mpr (by omega)
    rw [mesh_eval _ hi,eval_add,eval_sub,taylor_eval,mesh_eval _ hi,mesh_eval _ h₃,
      ← Nat.cast_succ,mesh_eval _ h₄]
    ring
  rw [he,eval_add,eval_sub,taylor_eval]

private lemma meshDiff_shift (g : ℕ → ℝ) (r s : ℕ) :
    meshDiff r (fun i => g (i+1)) s = meshDiff r g (s+1) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => rw [meshDiff,meshDiff,ih,ih]

private def extraMesh (n : ℕ) (f : ℕ → ℝ) (x : ℝ) (r : ℕ) : ℝ :=
  meshDiff r (fun s => (mesh (n+r) f).eval (x+(s:ℝ))) 0

private lemma extraMesh_succ (n : ℕ) (f : ℕ → ℝ) (x : ℝ) (r : ℕ) :
    extraMesh n f x (r+1) = extraMesh (n+1) f (x+1) r - extraMesh (n+1) f x r := by
  let g := fun i : ℕ => (mesh (n+1+r) f).eval (x+(i:ℝ))
  have hg : (fun i : ℕ => (mesh (n+1+r) f).eval (x+1+(i:ℝ))) = fun i => g (i+1) := by
    funext i
    simp only [g,Nat.cast_succ]
    congr 1
    ring
  unfold extraMesh
  rw [show n+(r+1)=n+1+r by omega,meshDiff,hg,meshDiff_shift]

private lemma pascal_sum (k : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ range (k+1+1), ((k+1).choose r:ℝ)*g r) =
      (∑ r ∈ range (k+1), (k.choose r:ℝ)*g r) +
      ∑ r ∈ range (k+1), (k.choose r:ℝ)*g (r+1) := by
  have hz : (∑ r ∈ range (k+1), (k.choose (r+1):ℝ)*g (r+1)) =
      ∑ r ∈ range k, (k.choose (r+1):ℝ)*g (r+1) := by
    rw [sum_range_succ]
    simp
  rw [sum_range_succ',sum_range_succ' (fun r => (k.choose r:ℝ)*g r)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,hz,
    Nat.choose_zero_right,Nat.cast_one]
  ring

private lemma mesh_translate_sum {n : ℕ} (hn : 0 < n) (k : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (mesh n (fun i => f (i+k))).eval x =
      ∑ r ∈ range (k+1), (k.choose r:ℝ) * extraMesh n f x r := by
  induction k generalizing n x with
  | zero => simp [extraMesh,meshDiff]
  | succ k ih =>
    have h : (fun i => f (i+(k+1))) = (fun i => f (i+1+k)) := by
      funext i
      rw [show i+(k+1)=i+1+k by omega]
    rw [h,mesh_one_shift hn (fun i => f (i+k)),ih hn,ih (by omega),ih (by omega),
      ← sum_sub_distrib,pascal_sum]
    congr 1
    exact sum_congr rfl fun r _ => by rw [extraMesh_succ,mul_sub]

/-- The shift by k uses differences of order r on meshes with r
extra nodes, for 0 ≤ r ≤ k. The evaluation point can be any real number. -/
theorem mesh_translate {N k : ℕ} (hk : k < N) (f : ℕ → ℝ) (x : ℝ) :
    (mesh (N-k) (fun i => f (i+k))).eval x =
      ∑ r ∈ range (k+1), (k.choose r:ℝ) *
        meshDiff r (fun s => (mesh (N-(k-r)) f).eval (x+(s:ℝ))) 0 := by
  rw [mesh_translate_sum (by omega : 0 < N-k)]
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  rw [extraMesh,show N-k+r=N-(k-r) by omega]

end TriangleMoments.LagInterpolation
end
