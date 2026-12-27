import TriangleMoments.High.MeshRoots

/-! The extrapolated rows change by close to a factor 1/2 under a unit
shift. Only k nodes can contribute to the edge discrepancy at lag k. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

variable {N k s t : ℕ}

private lemma tilt_calc {a n t N k B p q : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hn : 0 < N) (hr : N ≤ 2*(a+n))
    (hd : |a-n| ≤ k+1) (hk : 0 ≤ k) (hp : |p| ≤ B)
    (he : (a+n)*(a+t)*q = a*(a+t+1)*p) :
    |q - p/2| ≤ (k+3)*B/N := by
  have hb := (abs_nonneg p).trans hp
  have hf : |(a-n)*(a+t) + 2*a| ≤ (k+3)*(a+t) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a+t),abs_of_nonneg (by positivity : 0 ≤ 2*a)]
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ a+t by positivity)]
  rw [le_div_iff₀' hn]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a+t)
  calc
    _ = N*(a+t)*|q-p/2| := by ring
    _ ≤ 2*(a+n)*(a+t)*|q-p/2| := by gcongr
    _ = |((a-n)*(a+t)+2*a)*p| := by
      have hh : 0 ≤ 2*(a+n)*(a+t) := mul_nonneg (by linarith) (by positivity)
      rw [← abs_of_nonneg hh,← abs_mul]
      congr 1
      linarith only [he]
    _ ≤ (k+3)*(a+t)*B := by rw [abs_mul]; gcongr
    _ = _ := by ring

theorem cardinal_mesh_tilt (hN : 128 ≤ N) (hk : k < N) (ht : t < N-k) (hs : s ≤ 1) :
    |(cardinalStep (N-k-1) t).eval (-(N:ℝ)+↑(s+1:ℕ)) -
      (cardinalStep (N-k-1) t).eval (-(N:ℝ)+s)/2| ≤ ((k:ℝ)+3)*meshScale N/N := by
  have hn : (128:ℝ) ≤ N := by exact_mod_cast hN
  have hh : (s:ℝ) ≤ 1 := by exact_mod_cast hs
  have he : (↑(N-k:ℕ):ℝ) = N-(k:ℝ) := Nat.cast_sub hk.le
  apply tilt_calc (a:=(N:ℝ)-s) (n:=↑(N-k:ℕ)) (t:=t)
    (by linarith) (by positivity) (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) (N-k)])
    _ (by positivity) (cardinal_mesh_bound hk ht (by omega))
  · have h := mesh_cardinal_shift ht (-(N:ℝ)+s)
    rw [Nat.cast_add,Nat.cast_one, ← add_assoc]
    linarith only [h]
  · rw [he,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) s]

theorem edge_weight (N k : ℕ) :
    (∑ t ∈ range (N-k), |edgeTarget N k (t+1)|) ≤ (k:ℝ) := by
  let S := Ico (N/2-k) (N/2)
  have h (t : ℕ) : |edgeTarget N k (t+1)| ≤ if t ∈ S then 1 else 0 := by
    unfold edgeTarget S
    simp only [mem_Ico]
    split_ifs <;> norm_num <;> omega
  apply (sum_le_sum (s:=range (N-k)) fun t _ => h t).trans
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hc := card_le_card (show {t ∈ range (N-k) | t ∈ S} ⊆ S from
    fun _ hx => (mem_filter.mp hx).2)
  apply Nat.cast_le.mpr
  exact hc.trans (by unfold S; rw [Nat.card_Ico]; omega)

theorem mesh_value (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (mesh n f).eval x =
      ∑ t ∈ range n, f (t+1) * (cardinalStep (n-1) t).eval x := by
  simp only [mesh,eval_finsetSum,eval_mul,eval_C]

theorem mesh_bound (hk : k < N) (hs : s ≤ N) (f : ℕ → ℝ) :
    |(mesh (N-k) f).eval (-(N:ℝ)+s)| ≤
      (∑ t ∈ range (N-k), |f (t+1)|)*meshScale N := by
  rw [mesh_value,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (cardinal_mesh_bound hk (mem_range.mp ht) hs) (abs_nonneg _)

theorem edge_mesh_bound (hk : k < N) (hs : s ≤ N) :
    |(edgePoly N k).eval (-(N:ℝ)+s)| ≤ (k:ℝ)*meshScale N :=
  (mesh_bound hk hs _).trans (mul_le_mul_of_nonneg_right (edge_weight N k)
    (mesh_scale_pos (by omega)).le)

theorem edge_mesh_tilt (hN : 128 ≤ N) (hk : k < N) (hs : s ≤ 1) :
    |(edgePoly N k).eval (-(N:ℝ)+↑(s+1:ℕ)) -
      (edgePoly N k).eval (-(N:ℝ)+s)/2| ≤ (k:ℝ)*(((k:ℝ)+3)*meshScale N/N) := by
  rw [edgePoly,mesh_value,mesh_value,Finset.sum_div,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (edge_weight N k)
    (show 0 ≤ ((k:ℝ)+3)*meshScale N/N by unfold meshScale; positivity))
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  rw [mul_div_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (cardinal_mesh_tilt hN hk (mem_range.mp ht) hs)
    (abs_nonneg _)

end TriangleMoments.LagInterpolation
end
