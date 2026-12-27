import TriangleMoments.Packet.CosineRows

/-! Triangular multiplicities bound each row norm and guarantee enough
harmonic mass for an entire packet. -/

noncomputable section
namespace TriangleMoments.Packet
open Finset

variable {H l : ℕ}

lemma triangle_bounds (H l : ℕ) : 0 ≤ triangle H l ∧ triangle H l ≤ H := by
  constructor
  · unfold triangle
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  unfold triangle
  calc
    _ ≤ ∑ _u ∈ range H, (1:ℝ) := by
      refine sum_le_sum fun u _ => ?_
      by_cases he : ∃ v ∈ range H, H+u+v = l
      · obtain ⟨v,hv,he⟩ := he
        rw [sum_eq_single_of_mem v hv, ite_eq_left he]
        intro w _ hw
        rw [ite_eq_right (show H+u+w ≠ l by omega)]
      · push Not at he
        rw [sum_eq_zero (fun v hv => ite_eq_right (he v hv))]
        norm_num
    _ = _ := by simp

lemma triangle_total (H : ℕ) : (∑ l ∈ band H, triangle H l) = (H:ℝ)^2 := by
  unfold triangle
  rw [sum_comm]
  calc
    _ = ∑ u ∈ range H, ∑ _v ∈ range H, (1:ℝ) := by
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      have hu' := mem_range.mp hu
      have hv' := mem_range.mp hv
      have hm : H+u+v ∈ band H := mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [sum_ite_eq, ite_eq_left hm]
    _ = _ := by simp [sq]

theorem variance_le (hH : 1 ≤ H) (hl : l ∈ band H) : variance H l ≤ 36 := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hℓ := mem_Icc.mp hl
  have hu : (l:ℝ) ≤ 3*(H:ℝ) := by exact_mod_cast (show l ≤ 3*H by omega)
  obtain ⟨ht,ht'⟩ := triangle_bounds H l
  rw [variance_eq hH hl, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(3*(H:ℝ))^2 * (H:ℝ)^2 := by gcongr
    _ = _ := by ring

private theorem triangle_energy (hH : 1 ≤ H) :
    (H:ℝ)^3 ≤ 2 * ∑ l ∈ band H, (triangle H l)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq (band H) (fun _ => (1:ℝ)) (triangle H)
  have hc : (band H).card = 2*H := by rw [band,Nat.card_Icc]; omega
  simp only [one_mul, triangle_total, one_pow, sum_const, hc, nsmul_eq_mul, mul_one] at he
  push_cast at he
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by exact_mod_cast hH)
  linarith only [he]

theorem mass_ge (hH : 1 ≤ H) :
    2 ≤ ∑ l ∈ band H, (l:ℝ)⁻¹ * variance H l := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  calc
    _ ≤ 4/(H:ℝ)^3 * ∑ l ∈ band H, (triangle H l)^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [triangle_energy hH]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      have hhl : (H:ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp hl).1
      have hp' : 0 < (l:ℝ) := hp.trans_le hhl
      rw [variance_eq hH hl]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hhl (sq_nonneg (triangle H l))]

end TriangleMoments.Packet
end
