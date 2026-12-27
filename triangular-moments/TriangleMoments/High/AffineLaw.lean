import TriangleMoments.High.MeshLinear
import TriangleMoments.High.DiskSharp

/-! Matching bounds on the basic triangle for all affine estimators.
Grid rounding is the only error source in the model. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N : ℕ} {P : Filters} {q R : ℝ}

/-- A bias can be removed at the cost of a factor two by testing zero. -/
theorem remove_bias (hN : 3 ≤ N) (c : ℝ)
    (h : ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) + c - triangular N a| ≤ R) :
    0 ≤ R ∧ ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) - triangular N a| ≤ 2*R := by
  have hu : Model.Admissible N (fun _ => 0) :=
    Model.admissible_of_sum_abs_le_one hN (by simp) (by simp)
  have h0 := h _ hu
  have hc : |c| ≤ R := by
    have hz : rnd 0 = 0 := by norm_num [rnd]
    simpa [linearRule,readCode,applyRow,record,data,triangular,hz] using h0
  refine ⟨(abs_nonneg _).trans hc,?_⟩
  intro a ha
  rw [show ∀ x y : ℝ, x-y = (x+c-y)-c from fun _ _ => by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h a ha) hc)

theorem disk_affine_lower (hN : 32 ≤ N) (hq : 0 < q)
    (hscale : 8*N*q*(2*(N:ℝ))^N ≤ 1) (hp : finiteOrders N P) (c : ℝ)
    (h : ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) + c - triangular N a| ≤ R) :
    q*8^N ≤ 65536*Real.sqrt N*R := by
  obtain ⟨hR,hh⟩ := remove_bias (by omega) c h
  exact (disk_linear_lower hN hq hscale hp (by positivity) hh).trans_eq (by ring)

/-- The length-independent factor is uniform over all real coefficients
and intercepts, including those chosen separately for each N and q. -/
theorem affine_lower_sharp :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ} {q : ℝ}, 32 ≤ N → 0 < q →
      8*N*q*(2*(N:ℝ))^N ≤ 1 →
      ∀ (P : Filters), finiteOrders N P → ∀ (c R : ℝ),
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) + c - triangular N a| ≤ R) →
        q*8^N ≤ D*R := by
  obtain ⟨D,hD,hb⟩ := balanced_units_sharp
  refine ⟨2*D,by positivity,?_⟩
  intro N q hN hq hscale P hp c R he
  obtain ⟨hR,hh⟩ := remove_bias (by omega) c he
  have hn : (0:ℝ) < N := by positivity
  have hu : probeBounds N P (2*R/((N:ℝ)*q)) := by
    apply bounds_from_model (by omega) hq hscale
    rw [mul_div_cancel₀ _ (by positivity : (N:ℝ)*q ≠ 0)]
    exact hh
  have ht := hb hN hp (by positivity) hu
  field_simp at ht
  linarith only [ht]

/-- Two-sided law on the original balanced signal model. The upper
estimator actually meets its bound on *every* real signal. -/
theorem affine_law :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ} {q : ℝ}, 32 ≤ N → 0 < q →
      8*N*q*(2*(N:ℝ))^N ≤ 1 →
      (∀ (P : Filters), finiteOrders N P → ∀ (c R : ℝ),
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) + c - triangular N a| ≤ R) →
        q*8^N ≤ D*R) ∧
      (∃ P : Filters, finiteOrders N P ∧ ∀ a : Signal,
        |linearRule N q P (record N q a) - triangular N a| ≤ q*8^N) := by
  obtain ⟨D,hD,h⟩ := affine_lower_sharp
  exact ⟨D,hD,fun {N} _ hN hq hs =>
    ⟨h hN hq hs,cutFilters N,cut_orders N,cut_rule hq⟩⟩

end TriangleMoments.LagInterpolation
end
