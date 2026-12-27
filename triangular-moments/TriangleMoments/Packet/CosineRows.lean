import TriangleMoments.Packet.Base

/-! Orthogonality and row norms of the packet's real mixing matrix. -/

noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand Cancellation
open scoped ComplexConjugate

variable {N H l k : ℕ}

private lemma reflected_tone (hN : 0 < N) (hk : k ≤ N) (j : ℕ) :
    conj (tone N (N-k) j) = tone N k j := by
  have he := trace_tone hN j (k:ℤ) 0
  rw [sub_zero, ← Nat.cast_sub hk, PV.tone_swap N j k, PV.tone_swap N j (N-k)] at he
  simp only [Int.cast_zero, mul_zero, zero_div, neg_zero] at he
  rw [show phase 0 = 1 by simp [phase]] at he
  apply mul_right_cancel₀ (show tone N (N-k) j ≠ 0 from
    norm_ne_zero_iff.mp (by rw [tone, phase_norm]; norm_num))
  rw [he, mul_comm, Complex.mul_conj', tone, phase_norm]
  norm_num

theorem cosine_ortho (hH : 1 ≤ H) (hl : l ∈ band H) (hk : k ∈ band H) :
    (∑ j ∈ nodes H, (tone (8*H) l j).re * (tone (8*H) k j).re) =
      if l = k then 4*(H:ℝ) else 0 := by
  have hl' := mem_Icc.mp hl
  have hk' := mem_Icc.mp hk
  have hn : 3 ≤ 8*H := by omega
  have hl'' : l ∈ Icc 1 (8*H) := mem_Icc.mpr ⟨by omega, by omega⟩
  have h₁ := tone_ortho hn (dvd_refl _) hl''
    (show k ∈ Icc 1 (8*H) from mem_Icc.mpr ⟨by omega, by omega⟩)
  have h₂ := tone_ortho hn (dvd_refl _) hl''
    (show 8*H-k ∈ Icc 1 (8*H) from mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [ite_eq_right (show l ≠ 8*H-k by omega)] at h₂
  simp only [reflected_tone (by omega : 0 < 8*H) (by omega : k ≤ 8*H)] at h₂
  have hf : 2 * (∑ j ∈ nodes H, (tone (8*H) l j).re * (tone (8*H) k j).re) =
      (if l = k then (8*H:ℂ) else 0).re := by
    calc
      _ = (∑ j ∈ nodes H, tone (8*H) l j * conj (tone (8*H) k j)).re +
          (∑ j ∈ nodes H, tone (8*H) l j * tone (8*H) k j).re := by
            rw [Complex.re_sum, Complex.re_sum, ← sum_add_distrib, mul_sum]
            refine sum_congr rfl fun j _ => ?_
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring
      _ = _ := by rw [nodes,h₁,h₂]; simp
  split_ifs at hf ⊢ <;> simp at hf <;> linarith

theorem row_ortho (hH : 1 ≤ H) (hl : l ∈ band H) (hk : k ∈ band H) (hne : l ≠ k) :
    (∑ j ∈ nodes H, row H l j * row H k j) = 0 := by
  simp only [row, mul_mul_mul_comm _ (tone (8*H) l _).re _ (tone (8*H) k _).re,
    ← mul_sum, cosine_ortho hH hl hk, ite_eq_right hne, mul_zero]

theorem variance_eq (hH : 1 ≤ H) (hl : l ∈ band H) :
    variance H l = 4*(l:ℝ)^2 * triangle H l ^ 2 / (H:ℝ)^4 := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  unfold variance row
  simp only [mul_pow, ← mul_sum]
  have he := cosine_ortho hH hl hl
  rw [ite_eq_left rfl] at he
  simp only [← sq] at he
  rw [he, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp

end TriangleMoments.Packet
end
