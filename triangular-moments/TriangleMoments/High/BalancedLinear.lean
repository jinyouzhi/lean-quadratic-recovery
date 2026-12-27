import TriangleMoments.High.BalancedGrid
import TriangleMoments.High.Correct
import TriangleMoments.High.CutRule

/-! Linear rules on the finite observation triangle have an exponential
loss even on balanced inputs satisfying both original constraints. These
bounds use genuine fixed-grid rounding, with no adversarial perturbation. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N : ℕ} {P : Filters} {ρ q R : ℝ}

private lemma unit_ratios (hN : 32 ≤ N) (x : ℝ) (hx : -(N:ℝ) ≤ x) (hu : x+1 ≤ N) :
    |x/N| ≤ 1 ∧ |(x+1)/N| ≤ 1 ∧ |(2*x+1)/(2*N)| ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [abs_div, abs_of_pos hn,abs_of_pos (show (0:ℝ) < 2*N by positivity)]
  rw [div_le_iff₀ hn,div_le_iff₀ hn,div_le_iff₀ (by positivity : 0 < 2*(N:ℝ)),
    abs_le,abs_le,abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

private lemma adjacent_diff (hN : 32 ≤ N) (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    (x : ℝ) (hx : -(N:ℝ) ≤ x) (hu : x+1 ≤ N) :
    |(adjacentPoly N P).eval x - (adjacentPoly N P).eval 1| ≤ 30*ρ := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨a,b,c⟩ := unit_ratios hN x hx hu
  obtain ⟨u,v,w⟩ := unit_ratios hN 1 (by linarith) (by linarith)
  have ha := abs_le.mp (osc_eval (P 0) a u)
  have hb' := abs_le.mp (osc_eval (P 0) b v)
  have hc := abs_le.mp (osc_eval (P 1) c w)
  have hd := controlled_of_bounds hb
  have h0 := first_osc hN hp hd
  have h1 := second_osc hN hp hd
  have hsig : |polarity N| = 1 := by unfold polarity; split <;> norm_num
  rw [adjacent_eval,adjacent_eval,← mul_sub,abs_mul,hsig,one_mul,abs_le]
  constructor <;> linarith only [ha,hb',hc,h0,h1]

private lemma adjacent_control (hN : 32 ≤ N) (hp : finiteOrders N P)
    (hr : 0 ≤ ρ) (hb : probeBounds N P ρ)
    (x : ℝ) (hx : -(N:ℝ) ≤ x) (hu : x+1 ≤ N) :
    |(adjacentPoly N P).eval x| ≤ 31*ρ := by
  have he := adjacent_near (by omega : 3 ≤ N) hp hb 1 (mem_Icc.mpr (by omega))
  rw [ite_eq_right (by omega : 1 ≠ N/2),Nat.cast_one,sub_zero] at he
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have he' := he.trans (div_le_self hr
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*N) (n:=N)))
  exact (abs_le.mpr (by
    have ha := abs_le.mp (adjacent_diff hN hp hb x hx hu)
    have hm := abs_le.mp he'
    constructor <;> linarith only [ha,hm]))

/-- A lower bound in grid units inferred using only a finite family
of balanced two-point probes. -/
theorem balanced_units (hN : 32 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) : (8:ℝ)^N ≤ 98304 * (N:ℝ)^2 * ρ := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hx := approximate_needle hN hr (adjacentPoly N P)
    (adjacent_degree (by omega) hp) (adjacent_near (by omega) hp hb)
  have ha := adjacent_control hN hp hr hb (-(N:ℝ)+1) (by linarith) (by linarith)
  have hc := adjacent_control hN hp hr hb (-(N:ℝ)+2) (by linarith) (by linarith)
  apply (central_product_lower (by omega : 3 ≤ N)).trans
  rw [mul_assoc (128*(N:ℝ))]
  apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
  calc
    _ ≤ 128*(N:ℝ)*(12*N*(31*ρ+31*ρ+2*ρ)) := by gcongr
    _ = _ := by ring

/-- All real weights are allowed on s+k < N. No exactness hypothesis
or choice of tie-breaking beyond the model's own rounding is used. -/
theorem balanced_linear_lower (hN : 32 ≤ N) (hq : 0 < q)
    (hscale : 8*N*q*(2*(N:ℝ))^N ≤ 1) (hp : finiteOrders N P) (hR : 0 ≤ R)
    (h : ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) - triangular N a| ≤ R) :
    q*8^N ≤ 98304*N*R := by
  have hn : (0:ℝ) < N := by positivity
  have hb : probeBounds N P (R/((N:ℝ)*q)) := by
    apply bounds_from_model (by omega) hq hscale
    rw [mul_div_cancel₀ _ (by positivity : (N:ℝ)*q ≠ 0)]
    exact h
  have ht := balanced_units hN hp (by positivity) hb
  field_simp at ht
  linarith only [ht]

/-- Matching exponential scale for finite triangular linear rules on
the constrained model. The remaining factor in this sandwich is linear. -/
theorem balanced_linear_law (hN : 32 ≤ N) (hq : 0 < q)
    (hscale : 8*N*q*(2*(N:ℝ))^N ≤ 1) :
    (∀ P : Filters, finiteOrders N P → ∀ R : ℝ, 0 ≤ R →
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) - triangular N a| ≤ R) → q*8^N ≤ 98304*N*R) ∧
    (∃ P : Filters, finiteOrders N P ∧ ∀ a : Signal,
      |linearRule N q P (record N q a) - triangular N a| ≤ q*8^N) :=
  ⟨fun _ hp _ hR h => balanced_linear_lower hN hq hscale hp hR h,
    cutFilters N,cut_orders N,cut_rule hq⟩

end TriangleMoments.LagInterpolation
end
