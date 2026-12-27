import TriangleMoments.Rate.BudgetExamples

namespace TriangleMoments

/-!
The precision threshold. Every decision rule is allowed
the entire rounded array. The limit inferior is in the extended nonnegative
reals so sequences with very large or oscillating bit allocations are included.
-/
noncomputable section
namespace Risk
open Filter Asymptotics FixedGrid Moments
open scoped ENNReal

/-- Main finite-precision threshold, in literal minimax notation. -/
theorem precision_threshold (bits : ℕ → ℕ) :
    (fun n : ℕ => risk n (bits n)) =o[atTop] (fun n => (n:ℝ) * Real.log n ^ 3) ↔
      1 ≤ liminf (fun n : ℕ => ENNReal.ofReal
        (Real.log (1+(bits n:ℝ)) / Real.log n)) atTop :=
  (minimax_rate bits).trans ((criterion bits).trans (exponent_liminf bits))

/-- A positive deterministic lower bound, uniform over all budgets ≤ N^β. -/
theorem lower_risk {β : ℝ} (hb : 0 ≤ β) (hb' : β < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (b:ℝ) ≤ (N:ℝ)^β →
      (1-β) / 81920 * N * Real.log N ^ 3 ≤ risk N b := by
  let α := (1+β)/2
  have ha : 1/2 ≤ α := by unfold α; linarith
  have ha' : α < 1 := by unfold α; linarith
  have hbα : β < α := by unfold α; linarith
  filter_upwards [parameters ha ha',bit_room hbα] with N h hq
  intro b hm
  obtain ⟨a,c,h1,h2,hr,hg⟩ := fixed_band h ha' (hq _ b h.left hm)
  have hn := h.big
  apply risk_of_gap (by omega) h1 h2 hr
  apply le_trans _ hg
  exact le_of_eq (by unfold gain α; ring)

end Risk
end

end TriangleMoments
