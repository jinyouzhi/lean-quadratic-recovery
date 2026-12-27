import TriangleMoments.Packet.ScalesWidth

/-! Maximal sequences of scales separated by factors of four. -/
noncomputable section
namespace TriangleMoments.Packet
open Risk Finset

variable {N b L : ℕ}

theorem four_powers (hL : 0 < L) (hl : 20 ≤ Real.log N)
    (hroom : (L:ℝ)*Real.log N ^ 2 ≤ N) :
    ∃ (B : Finset ℕ) (M : ℕ),
      (∀ H ∈ B, L ≤ H ∧ H ≤ M) ∧ (∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J) ∧
      1 ≤ B.card ∧ (M:ℝ)*Real.log N ^ 2 ≤ N ∧
      (N:ℝ) < 4^B.card * ((L:ℝ)*Real.log N ^ 2) := by
  have hp : 0 < Real.log N := by linarith
  have hx : 1 ≤ (N:ℝ) / ((L:ℝ)*Real.log N ^ 2) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hroom
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<4)
  rw [le_div_iff₀ (by positivity), ← mul_assoc] at hn
  rw [div_lt_iff₀ (by positivity)] at hn'
  let f (k : ℕ) : ℕ := 4^k * L
  have hm : StrictMono f := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hij) hL
  have hc : ((range (n+1)).image f).card = n+1 := by
    rw [card_image_of_injective _ hm.injective, card_range]
  refine ⟨(range (n+1)).image f, f n, ?_, ?_, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hH
    have he : L = f 0 := by simp [f]
    exact ⟨he.trans_le (hm.monotone (Nat.zero_le i)), hm.monotone
      (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · intro H hH J hJ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hH
    obtain ⟨j,_,rfl⟩ := mem_image.mp hJ
    have hij : i+1 ≤ j := hm.lt_iff_lt.mp h
    rw [show 4*f i = f (i+1) by simp only [f, pow_succ']; ring]
    exact hm.monotone hij
  · rw [hc]; omega
  · simpa only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn
  · rw [hc]
    exact hn'

theorem amplitude_limit (hl : 20 ≤ Real.log N)
    (hm : (L:ℝ)*Real.log N ^ 2 ≤ N) :
    12*L ≤ N ∧ Real.log N / 4096 * Real.sqrt L ≤ Real.sqrt N / 4096 := by
  have hp : 0 < Real.log N := by linarith
  constructor
  · have h12 : (12:ℝ) ≤ Real.log N ^ 2 := by nlinarith only [hl]
    have hu := (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (α:=ℝ) L)).trans hm
    rw [mul_comm] at hu
    exact_mod_cast hu
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (by positivity),mul_comm]
  exact hm

end TriangleMoments.Packet
end
