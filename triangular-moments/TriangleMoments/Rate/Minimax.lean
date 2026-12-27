import TriangleMoments.Rate.RecoveryRate

namespace TriangleMoments

/-! Extended nonnegative reals handle unbounded decision rules. At every
N ≥ 3 the infimum is finite, so conversion to a real number is harmless.
No optimal rule or attainment of a supremum is assumed. -/
noncomputable section
namespace Risk
open Filter Real Moments FixedGrid Asymptotics
open scoped ENNReal
variable {N b : ℕ}

def worst (N b : ℕ) (E : Codes → ℝ) : ℝ≥0∞ :=
  ⨆ a : {x : Signal // Model.Admissible N x},
    ENNReal.ofReal |E (record N ((1/2)^b) a) - triangular N a|

def minimax (N b : ℕ) : ℝ≥0∞ := ⨅ E : Codes → ℝ, worst N b E

def risk (N b : ℕ) : ℝ := (minimax N b).toReal

theorem via_estimator {c : ℝ} {E : Codes → ℝ}
    (hE : ∀ a : Signal, Model.Admissible N a →
      |E (record N ((1/2)^b) a) - triangular N a| ≤ c) :
    minimax N b ≤ ENNReal.ofReal c :=
  le_trans (iInf_le _ E) (iSup_le fun a => ENNReal.ofReal_le_ofReal (hE a a.property))

theorem minimax_finite (hN : 3 ≤ N) (b : ℕ) : minimax N b ≠ ⊤ := by
  obtain ⟨E,hE⟩ := estimator hN b
  exact (lt_of_le_of_lt (via_estimator hE) ENNReal.ofReal_lt_top).ne

theorem upper_risk (hN : 3 ≤ N) (b : ℕ) :
    risk N b ≤ 65536 * N * Real.log (2*N)^2 * (1 + Real.log (1 + (N:ℝ)/(1+b))) := by
  obtain ⟨E,hE⟩ := estimator hN b
  have hf : 0 ≤ factor N b := zero_le_one.trans (factor_ge N b)
  have hu : 0 ≤ upper N b := by unfold upper; positivity
  exact (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) hu).mp (via_estimator hE)

theorem near_best (hN : 3 ≤ N) {c : ℝ} (hc : 0 ≤ c) (hr : risk N b < c) :
    ∃ E : Codes → ℝ, ∀ a : Signal, Model.Admissible N a →
       |E (record N ((1/2)^b) a) - triangular N a| ≤ c := by
  have hi := (ENNReal.lt_ofReal_iff_toReal_lt (minimax_finite hN b)).mpr hr
  obtain ⟨E,hE⟩ := iInf_lt_iff.mp hi
  refine ⟨E,fun a ha => (ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
  exact le_trans (le_iSup (fun x : {x : Signal // Model.Admissible N x} =>
    ENNReal.ofReal |E (record N ((1/2)^b) x) - triangular N x|) ⟨a,ha⟩) hE.le

theorem minimax_rate (bits : ℕ → ℕ) :
    (fun n : ℕ => risk n (bits n)) =o[atTop] (fun n => (n:ℝ) * Real.log n ^ 3)
      ↔ recovers bits := by
  rw [isLittleO_iff]
  constructor
  · intro h ε hε
    filter_upwards [h (show 0 < ε/2 by positivity),eventually_ge_atTop (3:ℕ)] with N hr hN
    have hp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
    have hx : 0 < ε * N * Real.log N ^ 3 := by positivity
    have hy : 0 ≤ risk N (bits N) := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hy,abs_of_nonneg (by positivity)] at hr
    apply near_best hN hx.le
    linarith only [hx,hr]
  intro h ε hε
  filter_upwards [h ε hε,eventually_ge_atTop (3:ℕ)] with N hr hN
  have hp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  have hx : 0 ≤ ε * N * Real.log N ^ 3 := by positivity
  have hy : 0 ≤ risk N (bits N) := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hy,abs_of_nonneg (by positivity),← mul_assoc]
  obtain ⟨_,hE⟩ := hr
  exact (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN _) hx).mp (via_estimator hE)

def ratio (bits : ℕ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (1+(bits n:ℝ)) / Real.log n)

theorem exponent_liminf (bits : ℕ → ℕ) :
    exponent bits ↔ 1 ≤ liminf (ratio bits) atTop := by
  constructor
  · intro h
    by_contra! hh
    let r := liminf (ratio bits) atTop
    have ht : r ≠ ⊤ := (lt_of_lt_of_le hh le_top).ne
    have hr : r.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr hh
    let η := (1-r.toReal)/2
    have hη : 0 < η := by unfold η; linarith
    have he : ENNReal.ofReal (1-η) ≤ r := by
      refine le_liminf_of_le (h := ?_)
      filter_upwards [h η hη] with n hn
      exact ENNReal.ofReal_le_ofReal hn
    have hl := (ENNReal.lt_ofReal_iff_toReal_lt ht).mpr (show r.toReal < 1-η by
      unfold η; linarith)
    exact (not_lt_of_ge he) hl
  intro h η hη
  have hu : ENNReal.ofReal (1-η) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf (hu.trans_le h),eventually_ge_atTop (2:ℕ)]
    with n hn h2
  have hden : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hnum : 0 ≤ Real.log (1+(bits n:ℝ)) := Real.log_nonneg (by simp)
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hnum hden.le)).mp hn.le

end Risk
end

end TriangleMoments
