import TriangleMoments.Examples.LogBounds

/-! Above exponent two, the remaining logarithm is of order log log N. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter
variable {N b : ℕ} {d : ℝ}

private theorem log_width_law (hN : 3 ≤ N) (hl : 20 ≤ Real.log N) (hd : 2 < d)
    (hy : 1 ≤ Real.log (Real.log N)) (hy' : 6/(d-2) ≤ Real.log (Real.log N))
    (hlo : Real.log N ^ d / 2 ≤ (N:ℝ) / (1+(b:ℝ)))
    (hhi : (N:ℝ) / (1+(b:ℝ)) ≤ Real.log N ^ d) :
    (d-2)/2 * Real.log (Real.log N) ≤ Real.log (1+Fine.ratio N b) ∧
      Real.log (1+Fine.ratio N b) ≤ (d+1) * Real.log (Real.log N) := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < Real.log N := by linarith
  have hr := Fine.ratio_nonneg N b
  have ht := Fine.transition_pos hN
  obtain ⟨htl,htu⟩ := Packet.width_comparison hn hl
  constructor
  · have hu : Real.log N^d / (8 * Real.log N^2) ≤ 1 + Fine.ratio N b := by
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [Fine.ratio,div_mul_eq_div_div (N:ℝ),
        show Real.log N^d / (8 * Real.log N^2) =
          Real.log N^d / 2 / (4 * Real.log N^2) by ring]
      exact div_le_div₀ (by positivity) hlo ht htu
    have he := Real.log_le_log (by positivity) hu
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hp,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at he
    push_cast at he
    rw [div_le_iff₀ (by linarith)] at hy'
    linarith only [he,hy',Windows.hi_log2]
  · have h₁ : 1 ≤ Real.log N^d := Real.one_le_rpow (by linarith) (by linarith)
    have h₂ : Fine.ratio N b ≤ Real.log N^d := by
      rw [Fine.ratio,div_mul_eq_div_div]
      exact (div_le_self (by positivity) (by nlinarith only [htl,hl])).trans hhi
    have hf := Real.log_le_log (by positivity : 0 < 1+Fine.ratio N b)
      (show 1+Fine.ratio N b ≤ 2*Real.log N^d by linarith only [h₁,h₂])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hp] at hf
    linarith only [hf,hy,Windows.hi_log2]

theorem fine_wide_law (hN : 3 ≤ N) (hl : 20 ≤ Real.log N) (hd : 2 < d)
    (hy : 1 ≤ Real.log (Real.log N)) (hy' : 6/(d-2) ≤ Real.log (Real.log N))
    (hlo : Real.log N ^ d / 2 ≤ (N:ℝ) / (1+(b:ℝ)))
    (hhi : (N:ℝ) / (1+(b:ℝ)) ≤ Real.log N ^ d) :
    (d-2)/2 * logScale N ≤ Fine.rate N b ∧
      Fine.rate N b ≤ 4*(d+1)*logScale N := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := sub_pos.mpr hd
  have has : 0 ≤ Real.log (Real.log N) := by linarith
  obtain ⟨htl,htu⟩ := Packet.width_comparison hn hl
  obtain ⟨h₁,h₂⟩ := log_width_law hN hl hd hy hy' hlo hhi
  have ht := Fine.transition_pos hN
  have hr := Real.log_nonneg (le_add_of_nonneg_right (Fine.ratio_nonneg N b) :
    (1:ℝ) ≤ 1 + Fine.ratio N b)
  have h₂' : 0 < d+1 := by linarith
  unfold Fine.rate logScale
  constructor
  · calc
      _ = (N:ℝ)*Real.log N^2*((d-2)/2*Real.log (Real.log N)) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (N:ℝ)*(4*Real.log N^2)*((d+1)*Real.log (Real.log N)) := by gcongr
      _ = _ := by ring

end TriangleMoments.Risk
end
