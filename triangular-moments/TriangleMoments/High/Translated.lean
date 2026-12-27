import TriangleMoments.Rate.MovingBand
import TriangleMoments.High.Scaling

/-! A translated interval preserves the small cardinality of the spectrum.
It yields a nonzero obstruction even at a linear budget of fractional bits. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Real Finset
variable {N L W b : ℕ}

/-- Logarithmic mass of a translated band, without a positive-part cutoff. -/
def translatedMass (N b : ℕ) : ℝ :=
  Real.log (1 + (rightEdge N:ℝ) / firstFrequency N b)

private theorem room_width {L₀ : ℕ} (h : Setup N L₀ W (1/2))
    (hl : 20 ≤ Real.log N) : 8 * W ≤ N := by
  have hh : (8:ℝ) ≤ 4*(Real.log N)^3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 3]
  have hb := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) W)).trans h.cap
  rw [mul_comm] at hb
  exact_mod_cast hb

private theorem room_mass (hL : 1 ≤ L) (hW : 1 ≤ W) (hs : L+W ≤ N) :
    1 ≤ (N:ℝ)*Real.log (1+(W:ℝ)/L) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hq : (1:ℝ) ≤ W := by exact_mod_cast hW
  have h0 : 0 < (W:ℝ) := by linarith
  have hi : (L:ℝ) + W ≤ N := by exact_mod_cast hs
  have hm := Real.one_sub_inv_le_log_of_pos (show 0 < 1+(W:ℝ)/L by positivity)
  rw [show 1 - (1+(W:ℝ)/L)⁻¹ = W/((L:ℝ)+W) by field_simp; ring] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (N:ℝ)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact hi.trans (le_mul_of_one_le_right (by positivity) hq)

/-- A uniform lower bound at every bit budget up to N/16384. -/
theorem translated_lower :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 16384*b ≤ N →
      1 ≤ risk N b ∧
      (N:ℝ)*Real.log N^2*translatedMass N b/20480 ≤ risk N b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [parameters (le_refl (1/2:ℝ)) (by norm_num),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 160)] with N h hl
  change 160 ≤ Real.log N at hl
  intro b hb
  let L := firstFrequency N b
  let W := rightEdge N
  let K := L + W - 1
  have hL₀ := h.start
  have hW₀ : leftEdge (1/2) N ≤ W := h.stop
  have hW : 8*W ≤ N := room_width h (by linarith)
  have hstart : leftEdge (1/2) N ≤ L := le_max_left _ _
  have hbit : 1024*b < L :=
    lt_of_lt_of_le (by omega) (le_max_right _ (1024*(1+b)))
  have hL : 8*L ≤ N := by
    change 8 * max (leftEdge (1/2) N) (1024*(1+b)) ≤ N
    omega
  have hs : L+W ≤ N := by omega
  have h1 : 1 ≤ L := by omega
  have h2 : 1 ≤ W := by omega
  have h3 : 0 < (L:ℝ) := by exact_mod_cast h1
  have hm : 1 ≤ (N:ℝ)*translatedMass N b := room_mass h1 h2 hs
  have hpos := pos_of_mul_pos_right (zero_lt_one.trans_le hm) (by positivity)
  have hprod : 20480 ≤ (N:ℝ)*Real.log N^2*translatedMass N b := by
    rw [mul_right_comm]
    apply le_trans (b:=(1:ℝ)*160^2)
    · norm_num
    gcongr
  have he : translatedMass N b = Real.log ((K:ℝ)+1) - Real.log L := by
    have hk : (K:ℝ)+1 = (L:ℝ)+W := by exact_mod_cast (show K+1 = L+W by omega)
    change Real.log (1+(W:ℝ)/L) = _
    rw [hk, ← Real.log_div (by positivity) h3.ne']
    congr 1
    field_simp
  have hbound := block_lower h (by linarith) hstart hbit hpos he.le
    (by omega) hL (by rw [Nat.card_Icc]; omega) (by linarith only [hprod])
  exact ⟨le_trans (by linarith only [hprod]) hbound, hbound⟩

/-- Exponential obstruction above a linear number of fractional bits. -/
theorem high_lower :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, N/16384 ≤ b →
      (2:ℝ)^(N/16384) ≤ (2:ℝ)^b * risk N b := by
  filter_upwards [translated_lower, eventually_ge_atTop (3:ℕ)] with N h hn
  intro b hb
  have he := grid_units_mono hn (N/16384) (b-N/16384)
  rw [Nat.add_sub_of_le hb] at he
  exact (le_mul_of_one_le_right (by positivity) (h (N/16384) (by omega)).1).trans he

end TriangleMoments.Risk
end
