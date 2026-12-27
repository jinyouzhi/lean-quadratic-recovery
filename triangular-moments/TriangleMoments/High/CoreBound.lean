import TriangleMoments.High.CoreSplit
import TriangleMoments.High.PadMiddle
import TriangleMoments.High.Abel

/-! Combining the shared end factors and Abel summation removes every
length-dependent prefactor from the padded estimator. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel Moments FixedGrid

variable {N k l p r t : ℕ} {q : ℝ}

theorem mass_plus (p q : ℝ[X]) : mass (p+q) ≤ mass p + mass q := by
  unfold mass
  simp only [coeff_add]
  apply (sum_le_sum fun i _ => abs_add_le (p.coeff i) (q.coeff i)).trans
  rw [sum_add_distrib]
  exact add_le_add (mass_le p _) (mass_le q _)

namespace Step

theorem abel_right (hN : 16 ≤ N) (hr : 16*r ≤ N) (hk : k < r)
    (hl : order N k ≤ 3*l) (hp : 2*(p+1) ≤ N-k) (hu : l ≤ p) :
    mass (∑ t ∈ Icc l p, padded N k t r) ≤
      (4/5:ℝ)^r * (((2*N).choose (order N k):ℝ)*middle (order N k)) := by
  have ht : p+r ≤ order N k := by unfold order; omega
  let S := ∑ t ∈ Icc l p, C ((-1:ℝ)^t * padWeight N k r t) * core N k r t
  let T := sharedEnd N k r * (1+X)^r
  have he : (∑ t ∈ Icc l p, padded N k t r) = S * T := by
    unfold S T
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have := mem_Icc.mp hi
    exact padded_core (by omega)
  have hs : mass S ≤ (3/4:ℝ)^r * mass (core N k r p) := by
    apply abel_mass hu (by positivity) (core N k r) (padWeight N k r)
    · exact fun t _ => core_alt _ _ _ _
    · exact fun t _ h => core_gap (by omega) (by omega)
    · intro t h
      have := mem_Icc.mp h
      exact pad_weight_bound (by omega) (by omega)
    · exact fun t _ _ => pad_weight_mono N k r t
  have hc := (shared_gain hN hr hk ht).trans
    (mul_le_mul_of_nonneg_left (basis_mass (by omega : k<N) (by omega : p ≤ order N k))
      (by positivity))
  rw [he]
  apply (mass_mul _ _).trans
  apply (mul_le_mul_of_nonneg_right hs (mass_nonneg _)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (3/4:ℝ)^r)).trans
  rw [← mul_assoc,← mul_pow,show (3/4:ℝ)*(16/15)=4/5 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (Nat.choose_le_middle _ _)

theorem abel_left (hr : 16*r ≤ N) (hk : k < r) (hl : l = (order N k+2)/3) :
    mass (∑ t ∈ range l, basis N k t) ≤
      (4/5:ℝ)^r * (((2*N).choose (order N k):ℝ)*middle (order N k)) := by
  have hlow : 15*r ≤ order N k := by unfold order; omega
  have hpos : 0 < l := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  apply (prefix_mass (by unfold order at hl; omega : 2*(t+1) ≤ N-k)).trans
  apply (basis_mass (by omega : k<N) (by omega : t ≤ order N k)).trans
  rw [mul_left_comm ((4/5:ℝ)^r)]
  exact mul_le_mul_of_nonneg_left (early_choose hlow (by omega)) (by positivity)

end Step

theorem pad_lag_sharp (hN : 16 ≤ N) (hr : 16*r ≤ N) (hk : k < N) :
    mass (padFilters N r k) ≤
      2*((((2*N).choose (order N k):ℝ)*middle (order N k)) *
        (if k < r then 2*(4/5:ℝ)^r else 1)) := by
  apply (pad_filters_cost N k r).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases ha : k < r
  · let l := (order N k+2)/3
    let p := (N-k)/2-1
    have hl : l ≤ p := by unfold l p order; omega
    have hp : p+1 = (N-k)/2 := by unfold p; omega
    rw [ite_eq_left ha,pad_split ha (rfl : l = _) hp hl]
    apply (mass_plus _ _).trans
    exact (add_le_add (Step.abel_left hr ha rfl)
      (Step.abel_right hN hr ha (by unfold l; omega) (by omega) hl)).trans_eq (by ring)
  · rw [ite_eq_right ha,mul_one,pad_inactive (le_of_not_gt ha)]
    apply (cut_mass hk).trans
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_middle _ _)) (by positivity)

/-- Uniform over all real signals. For each fixed gain the number
of additional readings is independent of the length once N ≥ 16r. -/
theorem pad_rule_sharp (hN : 16 ≤ N) (hr : 16*r ≤ N) (hq : 0 < q) (a : Signal) :
    |linearRule N q (padFilters N r) (record N q a) - triangular N a| ≤
      3*(4/5:ℝ)^r*q*8^N := by
  have he := linear_record_error (N:=N) hq (padFilters N r) a
  have hx : (∑ k ∈ range N, readLag N k (padFilters N r k) (data N a)) =
      triangular N a := padGrid_exact N r a
  rw [hx] at he
  have hc := sum_le_sum (s:=range N) (fun k hk => pad_lag_sharp hN hr (mem_range.mp hk))
  rw [← mul_sum] at hc
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  have h := mul_le_mul_of_nonneg_left (pad_middle_sum hN hr) hq.le
  linarith only [h]

end TriangleMoments.LagInterpolation
end
