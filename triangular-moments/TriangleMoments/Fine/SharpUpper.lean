import TriangleMoments.Fine.Width
import TriangleMoments.Fine.FineBias
import TriangleMoments.Rate.Minimax

/-! Uniform minimax upper bounds at and beyond the logarithmic crossover.
The estimators only need the pointwise and short-window constraints. -/
noncomputable section
namespace TriangleMoments.Fine
open Windows Moments FixedGrid CutKernel Approximation Finset
variable {N b : ℕ}

private lemma cap_scale (hN : 3 ≤ N) : ((N:ℝ)+1)*transition N ≤ cap N := by
  have ht := transition_pos hN
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right (by linarith : (N:ℝ)+1 ≤ 512*N) ht.le

private lemma finish {z : ℝ} (hN : 3 ≤ N) (hb : b ≤ N)
    (hz : z ≤ 4100*Real.log (1+ratio N b)) :
    1 + 10*cap N*z ≤ 21000000*rate N b := by
  have ht := transition_pos hN
  have hm := rate_min hN hb
  have hh := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (N:ℝ)*transition N)
  change 1 + 10*(512*N*transition N)*z ≤ _
  unfold rate at hm ⊢
  linarith only [hm,hh]

/-- A single estimator exists for the whole bounded short-window class,
with no balance or arithmetic-progression assumptions. -/
theorem fine_estimator (hN : 3 ≤ N) (hb : b ≤ N) :
    ∃ E : Codes → ℝ, ∀ a : Signal, (∀ i ∈ Icc 1 N, |a i| ≤ 1) → LogEnergy N a →
      |E (record N ((1/2)^b) a) - triangular N a| ≤ 21000000*rate N b := by
  have ht := transition_pos hN
  have hs := cap_scale hN
  by_cases h : 64 ≤ b ∧ 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2
  · obtain ⟨n,hn,ho,hbn,hcost⟩ := bit_choice hN h.1 h.2
    obtain ⟨E,hE⟩ := implement hN (by positivity : 0 < (1/2:ℝ)^b) (cut n)
    refine ⟨E,fun a ha he => ?_⟩
    have h1 := (hE a).trans
      ((mul_le_mul_of_nonneg_left (mass_cut hn (Z_ge hn ho)) (by positivity)).trans hcost)
    have h2 := fine_bias hN ha he.control ht hs hn ho
    apply (abs_sub_le _ (weighted a N (cut n)) _).trans
    exact (add_le_add h1 h2).trans (finish hN hb (high_width hN hb hn hbn))
  refine ⟨fun _ => 0, fun a ha he => ?_⟩
  have hl := bounded_modulus ha he.control ht hs 0 (by omega)
  have h0 : S a N 0 = 0 := by simp [S]
  rw [h0, Nat.dist_zero_left] at hl
  rw [total_eq]
  exact hl.trans (le_trans (le_add_of_nonneg_left zero_le_one)
    (finish hN hb (low_width hN h)))

/-- For every budget b ≤ N the logarithm has the transition scale log²(2N)
inside it. In particular the bound is O(N log² N) for b ≍ N/log² N. -/
theorem sharp_upper (hN : 3 ≤ N) (hb : b ≤ N) :
    Risk.risk N b ≤ 21000000 * rate N b := by
  obtain ⟨E,hE⟩ := fine_estimator hN hb
  have hu : 0 ≤ 21000000 * rate N b := by linarith only [rate_min hN hb]
  exact (ENNReal.le_ofReal_iff_toReal_le (Risk.minimax_finite hN b) hu).mp
    (Risk.via_estimator (E:=E) fun a ha => hE a ha.1 ha.2.2.2)

/-- Lipschitz-scale consequence for high precision. -/
theorem inverse_budget (hN : 3 ≤ N) (hb : b ≤ N) :
    Risk.risk N b ≤ 21000000 * ((N:ℝ)^2/(1+b:ℝ)) :=
  (sharp_upper hN hb).trans (mul_le_mul_of_nonneg_left (rate_upper hN b) (by norm_num))

end TriangleMoments.Fine
end
