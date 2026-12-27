import TriangleMoments.High.LagCost
import TriangleMoments.High.LagSupport
import TriangleMoments.Interpolation.Exact

/-!
Separate interpolation on each lag halves the exponent in the uniform
grid argument. The finite triangle of measurements s+k<N suffices.
-/
noncomputable section
namespace TriangleMoments
namespace LagInterpolation
open Finset FixedGrid Moments
variable {N : ℕ} {q B : ℝ}

/-- A bounded quadratic statistic can be estimated on all real signals.
The second conclusion specifies the finite set of codes used by the rule. -/
theorem quadratic_estimator (hq : 0 < q) (hB : 0 ≤ B) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) :
    ∃ E : Codes → ℝ, (∀ a : Signal,
      |E (record N q a) - quadratic N f a| ≤ Real.sqrt ((N:ℝ)/3)*q*B*2^(3*N)) ∧
      ∀ c d : Codes, (∀ s k, s+k < N → c s k = d s k) → E c = E d :=
  ⟨rule N q f, rule_bound hq hB hf, fun _ _ h => rule_congr q f h⟩

/-- Arbitrary bounded weights on the anti-diagonals of the full square. -/
theorem estimator (hq : 0 < q) (f : ℕ → ℝ) (hf : ∀ t ≤ 2*N, |f t| ≤ B) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - Interpolation.statistic N f a| ≤
        Real.sqrt ((N:ℝ)/3)*q*B*2^(3*N) := by
  have hB := (abs_nonneg _).trans (hf 0 (Nat.zero_le _))
  have hw (i : ℕ) (hi : i ∈ Icc 1 N) (j : ℕ) (hj : j ∈ Icc 1 N) : |f (i+j)| ≤ B := by
    have hu := mem_Icc.mp hi
    have hv := mem_Icc.mp hj
    exact hf _ (by omega)
  obtain ⟨E,hE,_⟩ := quadratic_estimator hq hB (fun i j => f (i+j)) hw
  exact ⟨E,hE⟩

/-- The triangular cut is a bounded anti-diagonal weight. -/
theorem triangle_estimator (N : ℕ) (hq : 0 < q) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - triangular N a| ≤ Real.sqrt ((N:ℝ)/3)*q*2^(3*N) := by
  have h := estimator (N:=N) (B:=1) hq (fun t => if t ≤ N then 1 else 0)
    (by intro t _; split <;> norm_num)
  simpa only [Interpolation.triangle, mul_one] using h

end LagInterpolation
namespace Risk

/-- High-precision minimax bound with the central binomial prefactor. -/
theorem lag_upper {N : ℕ} (hN : 3 ≤ N) (b : ℕ) :
    risk N b ≤ Real.sqrt ((N:ℝ)/3)*(1/2)^b*2^(3*N) := by
  obtain ⟨E,hE⟩ := LagInterpolation.triangle_estimator N (by positivity : 0 < (1/2:ℝ)^b)
  apply (ENNReal.le_ofReal_iff_toReal_le (minimax_finite hN b) (by positivity)).mp
  exact via_estimator (E:=E) (fun a _ => hE a)

/-- Same normalization as interpolation_upper, now with exponent 3N. -/
theorem lag_interpolation_upper {N : ℕ} (hN : 3 ≤ N) (b : ℕ) :
    risk N b ≤ (N:ℝ)^2*(1/2)^b*2^(3*N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : Real.sqrt ((N:ℝ)/3) ≤ (N:ℝ)^2 := by
    apply le_trans _ (le_self_pow₀ hn (by decide : 2 ≠ 0))
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hn]⟩
  apply (lag_upper hN b).trans
  gcongr

end Risk
end TriangleMoments
end
