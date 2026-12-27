import TriangleMoments.High.DiskPoint
import TriangleMoments.High.DiskCardinal
import TriangleMoments.High.DiskRead

/-! One nonreal evaluation improves the loss in the balanced lower
bound from linear to square-root in the number of grid points. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel

variable {N : ℕ} {ρ : ℝ}

theorem needle_disk (hN : 4 ≤ N) (p : ℝ[X]) (hp : p.natDegree < N)
    (he : ∀ i ∈ Icc 1 (N-1), p.eval (i:ℝ) = if i=N/2 then 1 else 0) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      8 * Real.sqrt N * ‖aeval (diskPoint N) p‖ := by
  let n := N-2
  let t := N/2-1
  have hn : n+2 = N := by unfold n; omega
  have ht : t ≤ n := by unfold t n; omega
  have ht' : t+1 = N/2 := by unfold t; omega
  have hh : ∀ i ∈ Icc 1 (n+1), p.eval (i:ℝ) = if i=t+1 then 1 else 0 := by
    rw [show n+1 = N-1 by omega,ht']
    exact he
  obtain ⟨a,rfl⟩ := needle_identity ht p (by omega) hh
  have hc : ((2*N-1).choose (N-1):ℝ) ≤ 4 * ((n+1+n).choose n:ℝ) := by
    rw [show 2*N-1 = 2*n+3 by omega,show N-1 = n+1 by omega,show n+1+n = 2*n+1 by omega]
    exact_mod_cast odd_two n
  have hz : (diskPoint N).re = -((n+1:ℕ):ℝ) := by
    have hnr : (n:ℝ)+2=N := by exact_mod_cast hn
    simp only [diskPoint,Nat.cast_add,Nat.cast_one]
    linarith
  have hv := cardinal_disk ht _ _ hz
  have ha := disk_affine hN a
  have heq : (t:ℝ)+1 = ((N/2:ℕ):ℝ) := by exact_mod_cast ht'
  have hm (a : ℝ) : algebraMap ℝ ℂ a = (a:ℂ) := rfl
  rw [heq,map_mul,map_add,map_one,map_mul,aeval_C,map_sub,aeval_X,aeval_C,hm,hm,
    Complex.ofReal_natCast,norm_mul]
  calc
    _ ≤ 4*((n.choose t:ℝ) * (n+1+n).choose n) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 4*‖aeval (diskPoint N) (cardinalStep n t)‖ :=
      mul_le_mul_of_nonneg_left hv (by norm_num)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ha
        (show 0 ≤ 4*‖aeval (diskPoint N) (cardinalStep n t)‖ by positivity)
      rw [mul_one] at h
      exact h.trans_eq (by ring)

theorem approximate_disk (hN : 4 ≤ N) (hr : 0 ≤ ρ)
    (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Icc 1 (N-1), |p.eval (i:ℝ) - (if i=N/2 then 1 else 0)| ≤ ρ / (2*(N:ℝ))^N) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      8*Real.sqrt N*(‖aeval (diskPoint N) p‖ + ρ) := by
  obtain ⟨q,hq,hval,Q,hQ,hm⟩ := correction_grid hN hr
    (fun i => p.eval (i:ℝ) - (if i=N/2 then 1 else 0)) he
  have hd : (p-q).natDegree < N := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq)
  have hv (i : ℕ) (hi : i ∈ Icc 1 (N-1)) :
      (p-q).eval (i:ℝ) = if i=N/2 then 1 else 0 := by
    rw [eval_sub, hval i hi, sub_sub_cancel]
  apply (needle_disk hN (p-q) hd hv).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [map_sub]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [hQ,aeval_comp,map_mul,aeval_C,aeval_X,map_inv₀,map_natCast]
  apply (disk_mass _ ?_).trans hm
  have hn : 0 < (N:ℝ) := by positivity
  rw [← div_eq_inv_mul,norm_div,Complex.norm_natCast,div_le_one hn]
  exact (disk_room (by omega : 2 ≤ N)).1

end TriangleMoments.LagInterpolation
end
