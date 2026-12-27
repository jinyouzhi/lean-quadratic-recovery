import TriangleMoments.High.Edge
import TriangleMoments.High.Limit

/-! A complete estimate through the final one-packet scale, including
the rounding of the last admissible integral bit budget. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid

/-- At b = floor(N/120) one extra simulation step may be necessary.
It loses at most a factor of two in the terminal lower bound. -/
theorem terminal_lower : ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 120*b ≤ N →
    3*(N:ℝ)/2^27 ≤ risk N b := by
  filter_upwards [high_edge] with N he
  intro b hb
  have hh : (2:ℝ)^b ≤ 2 * 2^(min b (N/120 - 1)) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^b)
  apply le_trans _ (he b)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 3*(N:ℝ)/2^27)).trans_eq (by ring)

theorem collision_extended :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 120*b ≤ N →
      ∃ a c : Signal, Model.Admissible N a ∧ Model.Admissible N c ∧
        record N ((1/2)^b) a = record N ((1/2)^b) c ∧
        Fine.rate N b / 2^45 ≤ |triangular N a - triangular N c| := by
  filter_upwards [sharp_collision,terminal_lower,eventually_ge_atTop (3:ℕ)] with N hs hl hN
  intro b hb
  by_cases h : 128*b ≤ N
  · exact hs b h
  have hn : 0 < (N:ℝ) := by positivity
  have hf : Fine.rate N b ≤ 128*(N:ℝ) := by
    apply (Fine.rate_upper hN b).trans
    rw [div_le_iff₀ (by positivity)]
    have hu : (N:ℝ) ≤ 128*(1+(b:ℝ)) := by exact_mod_cast (show N ≤ 128*(1+b) by omega)
    linarith only [mul_le_mul_of_nonneg_right hu hn.le]
  have hgap : 0 < 2*risk N b - Fine.rate N b / 2^45 := by
    linarith only [hf,hn,hl b hb]
  obtain ⟨a,c,h1,h2,he,hg⟩ := near_extremal_pair N b hgap
  exact ⟨a,c,h1,h2,he,by linarith only [hg]⟩

/-- Uniform minimax law for all b ≤ N/120. -/
theorem precision_extended :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 120*b ≤ N →
      let T := Real.log (2*(N:ℝ))^2
      let F := (N:ℝ)*T*Real.log (1+(N:ℝ)/((1+(b:ℝ))*T))
      F / 2^46 ≤ risk N b ∧ risk N b ≤ 21000000*F := by
  filter_upwards [collision_extended,eventually_ge_atTop (3:ℕ)] with N hc hN
  intro b hb
  obtain ⟨a,c,h1,h2,he,hg⟩ := hc b hb
  change Fine.rate N b / 2^46 ≤ risk N b ∧ risk N b ≤ 21000000*Fine.rate N b
  exact ⟨risk_of_gap hN h1 h2 he (le_trans (by ring_nf; exact le_rfl) hg),
    Fine.sharp_upper hN (by omega)⟩

theorem unitRadius_exponential :
    ∀ᶠ N : ℕ in atTop, (3*(N:ℝ)/2^27) * (2:ℝ)^(N/120) ≤ unitRadius N := by
  filter_upwards [terminal_lower] with N hl
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (hl (N/120) (by omega)) (by positivity)).trans
    (grid_units_le_unitRadius _ _)

theorem normalized_sandwich :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      (3*(N:ℝ)/2^27) * (2:ℝ)^(min b (N/120)) ≤ (2:ℝ)^b*risk N b ∧
      (2:ℝ)^b*risk N b ≤ unitRadius N ∧ unitRadius N ≤ 8^N := by
  filter_upwards [terminal_lower,eventually_ge_atTop (3:ℕ)] with N hl hN
  intro b
  refine ⟨?_,grid_units_le_unitRadius _ _,unitRadius_upper _⟩
  let m := min b (N/120)
  have hm : m ≤ b := min_le_left _ _
  have he := grid_units_mono hN m (b-m)
  rw [Nat.add_sub_of_le hm] at he
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (hl m (by unfold m; omega)) (by positivity)).trans he

end TriangleMoments.Risk
end
