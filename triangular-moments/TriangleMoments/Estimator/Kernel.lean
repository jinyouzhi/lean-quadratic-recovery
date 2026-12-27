import TriangleMoments.Estimator.KernelPoint

namespace TriangleMoments

/- The central interval of radius 1/(2n) contributes at least n³/16.
   To bound the absolute first moment, split at radius 1/n and integrate
   u*n⁴ in the inner part and u⁻³ in the outer part. -/
noncomputable section
namespace CutKernel
open intervalIntegral
open scoped Interval

variable {n : ℕ}

private theorem two_halves {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → f (-u) = f u) :
    (∫ u in (-1:ℝ)..1, f u) = 2 * (∫ u in (0:ℝ)..1, f u) := by
  have h : (∫ u in (-1:ℝ)..0, f u) = ∫ u in (0:ℝ)..1, f u := by
    have e := integral_comp_neg (a:=0) (b:=1) f
    rw [neg_zero] at e
    rw [← e]
    apply integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
    exact he u hu.1 hu.2
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1),h,two_mul]

theorem Z_ge (hn : 1 ≤ n) (ho : Odd n) : (n:ℝ)^3 / 16 ≤ Z n := by
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hm
  let a := 1 / (2*(n:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  have low : (∫ _u in (0:ℝ)..a, ((n:ℝ)/2)^4) ≤ ∫ u in (0:ℝ)..a, (K n).eval u := by
    refine integral_mono_on_of_le_Ioo ha.le (continuous_const.intervalIntegrable _ _)
      ((K_continuous n).intervalIntegrable _ _) ?_
    intro u hu
    refine K_lower ho hu.1 (hu.2.le.trans ha') ?_
    have hb := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp hu.2.le
    linarith only [hb]
  have high : 0 ≤ ∫ u in a..1, (K n).eval u :=
    integral_nonneg_of_forall ha' (K_nonneg n)
  rw [integral_const, smul_eq_mul, sub_zero] at low
  rw [Z,two_halves (K_continuous n) (fun _ => K_symm ho),
    ← integral_add_adjacent_intervals ((K_continuous n).intervalIntegrable 0 a)
      ((K_continuous n).intervalIntegrable a 1)]
  have eq : a * ((n:ℝ)/2)^4 = (n:ℝ)^3/32 := by
    unfold a
    field_simp
    ring
  rw [eq] at low
  linarith only [low,high]

private theorem moment_continuous (n : ℕ) :
    Continuous fun u : ℝ => |u| * (K n).eval u :=
  continuous_id.abs.mul (K_continuous n)

private theorem moment_near (hn : 1 ≤ n) (ho : Odd n) :
    (∫ u in (0:ℝ)..(1/n), |u| * (K n).eval u) ≤ (n:ℝ)^2/2 := by
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hm
  have ha : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using hm)
  calc
    _ ≤ ∫ u in (0:ℝ)..(1/n), u * (n:ℝ)^4 := by
      refine integral_mono_on_of_le_Ioo (by positivity)
        ((moment_continuous n).intervalIntegrable _ _)
        ((continuous_id.mul continuous_const).intervalIntegrable _ _) ?_
      intro u hu
      rw [abs_of_pos hu.1]
      exact mul_le_mul_of_nonneg_left (K_upper ho hu.1 (hu.2.le.trans ha)).1 hu.1.le
    _ = _ := by
      rw [integral_mul_const,integral_id]
      field_simp
      ring

private theorem moment_far (hn : 1 ≤ n) (ho : Odd n) :
    (∫ u in (1/(n:ℝ))..1, |u| * (K n).eval u) ≤ ((n:ℝ)^2-1)/2 := by
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hm
  have ha : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using hm)
  have hz : (0:ℝ) ∉ [[1/(n:ℝ),1]] := by
    rw [Set.uIcc_of_le ha]
    exact fun h => (show 0 < 1 / (n:ℝ) by positivity).not_ge h.1
  calc
    _ ≤ ∫ u in (1/(n:ℝ))..1, u ^ (-3:ℤ) := by
      refine integral_mono_on ha ((moment_continuous n).intervalIntegrable _ _)
        (intervalIntegrable_zpow (Or.inr hz)) ?_
      intro u hu
      have hp : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      rw [abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left (K_upper ho hp hu.2).2 hp.le).trans_eq ?_
      rw [show (-3:ℤ) = -↑(3:ℕ) by decide,zpow_neg,zpow_natCast]
      field_simp
    _ = _ := by
      rw [integral_zpow (Or.inr ⟨by decide,hz⟩)]
      norm_num
      ring

theorem moment_le (hn : 1 ≤ n) (ho : Odd n) :
    (∫ u in (-1:ℝ)..1, |u| * (K n).eval u) ≤ 2*(n:ℝ)^2 - 1 := by
  have he : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |-u| * (K n).eval (-u) = |u| * (K n).eval u :=
    fun _ h t => by rw [abs_neg,K_symm ho h t]
  rw [two_halves (moment_continuous n) he,
    ← integral_add_adjacent_intervals ((moment_continuous n).intervalIntegrable 0 (1/(n:ℝ)))
      ((moment_continuous n).intervalIntegrable (1/(n:ℝ)) 1)]
  linarith only [moment_near hn ho,moment_far hn ho]

theorem normalized (hn : 1 ≤ n) (ho : Odd n) :
    Continuous (density n) ∧ (∀ u, 0 ≤ density n u) ∧
    (∫ u in (-1:ℝ)..1, density n u) = 1 ∧
    (∫ u in (-1:ℝ)..1, |u| * density n u) ≤ 32 / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz := Z_ge hn ho
  have hp : 0 < Z n := lt_of_lt_of_le (by positivity) hz
  refine ⟨(K_continuous n).div_const _,fun u => div_nonneg (K_nonneg n u) hp.le,?_,?_⟩
  · unfold density
    rw [integral_div]
    exact div_self hp.ne'
  · simp only [density,← mul_div_assoc,integral_div]
    rw [div_le_div_iff₀ hp hn']
    linarith only [hz,mul_le_mul_of_nonneg_right (moment_le hn ho) hn'.le,hn']

end CutKernel
end

end TriangleMoments
