import TriangleMoments.High.FixedGain
import TriangleMoments.High.Overview

/-! Minimax interpretation of the comparison of observation sets.
For the affine class we take the infimum of feasible finite radii.
The cut estimator makes this a nonempty subset of the nonnegative reals. -/
noncomputable section
namespace TriangleMoments.Risk
open LagInterpolation Moments FixedGrid Filter Asymptotics

variable {N b r : ℕ}

def affineRadii (N b : ℕ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ (P : Filters) (c : ℝ), finiteOrders N P ∧
    ∀ a : Signal, Model.Admissible N a →
    |linearRule N ((1/2)^b) P (record N ((1/2)^b) a) + c - triangular N a| ≤ R}

def affineRisk (N b : ℕ) : ℝ := sInf (affineRadii N b)

theorem cut_mem_affine (N b : ℕ) : (1/2:ℝ)^b * 8^N ∈ affineRadii N b :=
  ⟨by positivity,cutFilters N,0,cut_orders N,fun a _ => by
    rw [add_zero]; exact cut_rule (by positivity) a⟩

theorem affine_upper (N b : ℕ) : affineRisk N b ≤ (1/2:ℝ)^b * 8^N :=
  csInf_le ⟨0,fun _ hx => hx.1⟩ (cut_mem_affine N b)

theorem risk_le_affine (hN : 3 ≤ N) (b : ℕ) : risk N b ≤ affineRisk N b := by
  apply le_csInf ⟨_,cut_mem_affine N b⟩
  rintro R ⟨hR,P,c,_,he⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) hR).mp
  exact via_estimator (E:=fun d => linearRule N ((1/2)^b) P d + c) he

/-- Both constants are absolute. The all-record minimax risk can be much
smaller because it also admits arbitrary decoders and higher powers. -/
theorem affine_minimax :
    ∃ D : ℝ, 0 < D ∧ ∀ {N b : ℕ}, 32 ≤ N →
      8*N*(1/2:ℝ)^b*(2*(N:ℝ))^N ≤ 1 →
      (1/2:ℝ)^b*8^N / D ≤ affineRisk N b ∧
      affineRisk N b ≤ (1/2:ℝ)^b*8^N := by
  obtain ⟨D,hD,h⟩ := affine_lower_sharp
  refine ⟨D,hD,?_⟩
  intro N b hN hb
  refine ⟨le_csInf ⟨_,cut_mem_affine N b⟩ ?_,affine_upper _ _⟩
  rintro R ⟨_,P,c,hp,he⟩
  exact (div_le_iff₀' hD).mpr (h hN (by positivity) hb P hp c R he)

theorem pad_upper_sharp (hN : 16 ≤ N) (hr : 16*r ≤ N) (b : ℕ) :
    risk N b ≤ 3*(4/5:ℝ)^r*(1/2:ℝ)^b*8^N := by
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite (by omega : 3 ≤ N) b)
    (by positivity)).mp
  exact via_estimator (E:=linearRule N ((1/2)^b) (padFilters N r))
    (fun a _ => pad_rule_sharp hN hr (by positivity) a)

theorem exponential_advantage :
    ∃ C : ℝ, 0 < C ∧ ∀ {N b : ℕ}, 32 ≤ N →
      8*N*(1/2:ℝ)^b*(2*(N:ℝ))^N ≤ 1 →
      risk N b ≤ C*(4/5:ℝ)^(N/16)*affineRisk N b ∧
      risk N b ≤ C*N*(4/5:ℝ)^(N/8)*affineRisk N b := by
  obtain ⟨D,hD,h⟩ := affine_minimax
  refine ⟨3*D,by positivity,?_⟩
  intro N b hN hb
  have ht := (div_le_iff₀' hD).mp (h hN hb).1
  constructor
  · apply (pad_upper_sharp (by omega) (by omega : 16*(N/16) ≤ N) b).trans
    have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*(4/5:ℝ)^(N/16) by positivity)
    linarith only [hu]
  · apply (pad_upper (by omega) (by omega : 8*(N/8) ≤ N) b).trans
    have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*N*(4/5:ℝ)^(N/8) by positivity)
    linarith only [hu]

theorem full_smaller (bits : ℕ → ℕ)
    (hb : ∀ᶠ N : ℕ in atTop, (N+1)*(Nat.log 2 N+3) ≤ bits N) :
    (fun N => risk N (bits N)) =o[atTop] (fun N => affineRisk N (bits N)) := by
  obtain ⟨C,hC,h⟩ := exponential_advantage
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε/C by positivity) (show (4/5:ℝ) < 1 by norm_num)
  filter_upwards [hb,eventually_ge_atTop (32:ℕ),eventually_ge_atTop (16*r)] with N hb hN hroom
  have ht := (h hN (bits_suffice hN hb)).1
  have h₀ : 0 ≤ risk N (bits N) := ENNReal.toReal_nonneg
  have ha := h₀.trans (risk_le_affine (by omega) _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₀,abs_of_nonneg ha]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ ha
  rw [← le_div_iff₀' hC]
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
    (by omega : r ≤ N/16)).trans hr.le

end TriangleMoments.Risk
end
