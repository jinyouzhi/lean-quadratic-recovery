import TriangleMoments.High.MeshControl
import TriangleMoments.High.EdgeSign
import TriangleMoments.High.MixTranslate

/-! Joint extrapolation over the early lags forces the full exponential
scale, with a constant independent of the length. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

theorem probe_amplification :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {P : Filters} {ρ : ℝ},
      128 ≤ N → finiteOrders N P → 0 ≤ ρ → probeBounds N P ρ →
        meshScale N ≤ C * meshAllowance N ρ := by
  obtain ⟨C,hC,h⟩ := mix_estimate
  refine ⟨512*C, by positivity, ?_⟩
  intro N P ρ hN hp hr hb
  let f := meshData N P
  let β := fun k => edgeSign N * edgeValue N k
  have hle := mesh_allowance_le hN hr
  have hclose (k : ℕ) (hk : k ≤ N/32) :
      |meshU N f k 0 + meshV N f k 0 - β k| ≤ meshAllowance N ρ := by
    simpa only [β,edgeValue,Nat.cast_zero,add_zero] using
      (mesh_close hN hp hr hb (by omega : k ≤ N/32+3) (by omega : 0 ≤ N)).trans hle
  have hV (k : ℕ) (hk : k ≤ N/32) :
      meshV N f k 0 = ∑ r ∈ range (k+1),
        (k.choose r:ℝ) * meshDiff r (meshU N f (k-r)) 0 := by
    rw [meshV,Nat.cast_zero,add_zero]
    exact mesh_translate (by omega : k < N) f (-(N:ℝ))
  have hh := h N (meshAllowance N ρ) (meshU N f) (meshV N f) β hN (by linarith)
    (mesh_u_control hN hp hr hb) hV hclose
    (fun j hj => edge_odd hN (by omega : 32*(2*j+1) ≤ N))
  rw [mul_assoc]
  exact (edge_one hN).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

private lemma absorb_mesh {B A C n : ℝ} (hc : 0 < C) (hn : 8*C ≤ n) (hb : 0 ≤ B)
    (he : B ≤ C*(64*A+4*(B/n))) : B ≤ (128*C)*A := by
  have hn' : 0 < n := by linarith
  have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ B/n by positivity)
  rw [mul_div_cancel₀ _ hn'.ne'] at ht
  linarith only [ht,he]

/-- A single absolute constant works at every length N ≥ 32, once
the normalized two-point probes are admissible. -/
theorem balanced_units_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {P : Filters} {ρ : ℝ},
      32 ≤ N → finiteOrders N P → 0 ≤ ρ → probeBounds N P ρ →
        (8:ℝ)^N ≤ C * N * ρ := by
  obtain ⟨C,hC,h⟩ := probe_amplification
  let D := 98304*(128+8*C)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro N P ρ hN hp hr hb
  have hn : (0:ℝ) < N := by positivity
  by_cases hl : 128+8*C ≤ N
  · have h128 : 128 ≤ N := by
      exact_mod_cast (show (128:ℝ) ≤ N by linarith)
    have ht := absorb_mesh hC (by linarith : 8*C ≤ N)
      (mesh_scale_pos (by omega : 0 < N)).le (h h128 hp hr hb)
    have hw : 128*C ≤ D := by unfold D; linarith
    have he := ht.trans (mul_le_mul_of_nonneg_right hw hr)
    rw [meshScale,div_le_iff₀ hn] at he
    exact he.trans_eq (by ring)
  · apply (balanced_units hN hp hr hb).trans
    rw [pow_two,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_ge hl) (by norm_num : (0:ℝ) ≤ 98304)) hn.le

end TriangleMoments.LagInterpolation
end
