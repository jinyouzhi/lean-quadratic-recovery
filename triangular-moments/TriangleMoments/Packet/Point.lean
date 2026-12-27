import TriangleMoments.Packet.PointExpand

/-! Uniform pointwise control of a packet. The estimate is deterministic in
the signs, so spikes need no probability budget. -/
noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand
variable {N H : ℕ} {A : ℝ} {τ : ℂ} {g : ℤ → ℝ} {ε : ℕ → ℝ}

namespace Wave

theorem blend_norm (hH : 1 ≤ H) (hε : ∀ j, |ε j| = 1) (N : ℕ) (x : ℤ) :
    ‖blend N H ε x‖ ≤ energy H := by
  unfold blend
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hε,one_mul]
  exact pair_norm hH N x

theorem blend_diff (hH : 1 ≤ H) (hε : ∀ j, |ε j| = 1) (N : ℕ) (x : ℤ) :
    ‖blend N H ε x - blend N H ε (x-1)‖ ≤ 3 * ratio N H * energy H := by
  rw [blend,blend,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,hε,one_mul]
  exact pair_diff hH N x

theorem weighted (hH : 1 ≤ H) (hg : ∀ i, |g i| ≤ 1)
    (hlip : ∀ i, |g i - g (i-1)| ≤ (H:ℝ)/N) (hε : ∀ j, |ε j| = 1) (x : ℤ) :
    ‖(g x:ℂ)*blend N H ε x - (g (x-1):ℂ)*blend N H ε (x-1)‖ ≤
      (3 * ratio N H + (H:ℝ)/N) * energy H := by
  rw [show (g x:ℂ)*blend N H ε x - (g (x-1):ℂ)*blend N H ε (x-1) =
    (g x:ℂ)*(blend N H ε x - blend N H ε (x-1)) +
    ((g x:ℂ)-g (x-1))*blend N H ε (x-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (hg x)).trans (blend_diff hH hε N x))
    (mul_le_mul (hlip x) (blend_norm hH hε N (x-1)) (norm_nonneg _) (by positivity))

private lemma evaluate (hN : 3 ≤ N) (hH : 1 ≤ H) (hA : 0 ≤ A) :
    scale N H A * ((3 * ratio N H + (H:ℝ)/N) * energy H) ≤
      256*A*Real.sqrt H/Real.sqrt N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  calc
    _ = 176*(A*Real.sqrt H/Real.sqrt N) := by
      unfold scale ratio energy
      field_simp
      simp only [Real.sq_sqrt hn.le, Real.sq_sqrt hh.le]
      ring
    _ ≤ 256*(A*Real.sqrt H/Real.sqrt N) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Wave

open Wave

/-- For any signs the packet has size O(A√(H/N)), including at the
boundary of the supporting envelope. -/
theorem point (hN : 3 ≤ N) (hH : 1 ≤ H) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : ∀ i, |g i| ≤ 1) (hlip : ∀ i, |g i - g (i-1)| ≤ (H:ℝ)/N)
    (hε : ∀ j, |ε j| = 1) (x : ℤ) :
    ‖FourierBand.signal N A τ g (band H) (coeff H ε) x‖ ≤
      256*A*Real.sqrt H/Real.sqrt N := by
  have hp : 0 ≤ scale N H A := by unfold scale; positivity
  rw [signal_diff, primitive_eq hH, primitive_eq hH, ← mul_sub, norm_mul,
    norm_mul,hτ,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (weighted hH hg hlip hε x) hp).trans (evaluate hN hH hA)

end TriangleMoments.Packet
end
