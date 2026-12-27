import TriangleMoments.Sharp
import TriangleMoments.High.Exponent

/-! A terminal packet at the largest admissible frequency scale.
Its linear gap persists in grid units, even at superlinear precision. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid

/-- The packet with H = ⌊N/12⌋ and fixed amplitude √12/4096 gives a
linear gap up to the last budget for which 10 b < ⌊N/12⌋ is guaranteed. -/
theorem high_edge_collision :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, b ≤ N/120 - 1 →
      ∃ a c : Signal, Model.Admissible N a ∧ Model.Admissible N c ∧
        record N ((1/2)^b) a = record N ((1/2)^b) c ∧
        3*(N:ℝ)/2^25 ≤ |triangular N a - triangular N c| := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [parameters (le_refl (1/2:ℝ)) (by norm_num),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20),
    eventually_ge_atTop ((2:ℕ)^27)] with N h hl hN
  change 20 ≤ Real.log N at hl
  let L := N/12
  let A := Real.sqrt 12/4096
  have hR : 12*rightEdge N ≤ N := by
    have hc : (12:ℝ) ≤ 4*(Real.log N)^3 := by
      linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 20 by norm_num) hl 3]
    have h' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (rightEdge N))).trans h.cap
    rw [mul_comm] at h'
    exact_mod_cast h'
  have hs : leftEdge (1/2) N ≤ L := h.stop.trans (by unfold L; omega)
  have hs' : (leftEdge (1/2) N:ℝ) ≤ L := by exact_mod_cast hs
  have hL := h.start.trans hs
  have hM : 12*L ≤ N := by unfold L; omega
  have hroot := h.root.trans (pow_le_pow_left₀ (by positivity) hs' 2)
  have hroom : Real.log N ≤ (L:ℝ)/65536 := by linarith only [h.room, hs']
  have hf : Packet.Family {L} L L := by
    refine ⟨by omega, ?_, ?_⟩ <;> simp
  have ha : A ≤ Real.log N / 4096 := by
    have hu : Real.sqrt 12 ≤ 20 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    exact div_le_div_of_nonneg_right (hu.trans hl) (by norm_num)
  have ha' : A*Real.sqrt L ≤ Real.sqrt N / 4096 := by
    unfold A
    rw [div_mul_eq_mul_div, ←Real.sqrt_mul (by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.sqrt_le_sqrt (by exact_mod_cast hM)
  have hval : (N:ℝ)*A^2*({L}:Finset ℕ).card = 3*(N:ℝ)/2^22 := by
    rw [card_singleton, Nat.cast_one, mul_one]
    unfold A
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hgain : 4 ≤ (N:ℝ)*A^2*({L}:Finset ℕ).card := by
    rw [hval]
    linarith only [show (2:ℝ)^27 ≤ N by exact_mod_cast hN]
  intro b hb
  have hbit : 10*b < L := by unfold L; omega
  obtain ⟨a,c,h1,h2,hr,hg⟩ := hf.collision (by omega) hL (by omega) hM hl
    (by unfold A; positivity) ha ha' hroot (h.logpow.trans hs') hroom hgain hbit
  rw [hval] at hg
  exact ⟨a,c,h1,h2,hr,le_trans (by linarith only) hg⟩

/-- At any budget the normalized risk dominates the gap at the smaller
of that budget and the edge of the packet range. -/
theorem high_edge :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      (3*(N:ℝ)/2^26) * (2:ℝ)^(min b (N/120 - 1)) ≤ (2:ℝ)^b * risk N b := by
  filter_upwards [high_edge_collision, eventually_ge_atTop (3:ℕ)] with N hc hN
  intro b
  let k := min b (N/120 - 1)
  have hk : k ≤ b := min_le_left _ _
  obtain ⟨a,c,h1,h2,hr,hg⟩ := hc k (min_le_right _ _)
  have hl : 3*(N:ℝ)/2^26 ≤ risk N k :=
    risk_of_gap hN h1 h2 hr (le_trans (by linarith only) hg)
  have he := grid_units_mono hN k (b-k)
  rw [Nat.add_sub_of_le hk] at he
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans he

/-- The explicit exponential sandwich at the original cutoff N/128,
with the extra linear prefactor supplied by the terminal packet. -/
theorem high_linear_sandwich :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, N/128 ≤ b →
      (3*(N:ℝ)/2^26) * (2:ℝ)^(N/128) ≤ (2:ℝ)^b * risk N b ∧
      (2:ℝ)^b * risk N b ≤ (2:ℝ)^(8*N) := by
  filter_upwards [high_edge, high_sandwich, eventually_ge_atTop (65536:ℕ)] with N h hs hN
  intro b hb
  refine ⟨le_trans ?_ (h b), (hs b (by omega)).2⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (le_min hb (by omega))

end TriangleMoments.Risk
end
