import TriangleMoments.Rate.RecoveryRate

namespace TriangleMoments

/-! Bandwidth parameters and the logarithmic mass of the harmonic band. -/
noncomputable section
namespace Risk
open Real Filter Finset
variable {N L K : ℕ} {α β c x : ℝ}

theorem log_mass (hL : 1 ≤ L) (hK : L ≤ K) :
    Real.log ((K:ℝ)+1) - Real.log L ≤ ∑ j ∈ Icc L K, (j:ℝ)⁻¹ := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← sum_Icc_sub hK (fun j => Real.log j)]
  refine sum_le_sum ?_
  intro j hj
  have hj1 := (mem_Icc.mp hj).1
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  push_cast
  rw [← Real.log_div (by positivity) hjp.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  apply le_of_eq
  field_simp
  ring

theorem logpow_bound (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^4 ≤ x^c := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (4:ℝ) hc).bound
    (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (1:ℝ)] with x hx h1
  have h0 : 0 < x := by linarith
  rw [Real.rpow_ofNat,Real.norm_eq_abs,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (show 0 ≤ (Real.log x)^4 by positivity),abs_of_nonneg (show 0 ≤ x^c by positivity)] at hx
  exact hx

def leftEdge (α : ℝ) (N : ℕ) := ⌈(N:ℝ)^α⌉₊
def rightEdge (N : ℕ) := ⌊(N:ℝ)/(4*(Real.log N)^3)⌋₊
def gain (α : ℝ) := (1-α)/(10*32^2)

theorem gain_pos (hα : α < 1) : 0 < gain α := by
  unfold gain
  exact div_pos (sub_pos.mpr hα) (by norm_num)

theorem log_separation (ha : 1/2 ≤ α) (hx : 1 < x)
    (hl : x^α ≤ L) (hl' : (L:ℝ) < x^α+1)
    (hk : x/(4*(Real.log x)^3) < (K:ℝ)+1)
    (hh : 4*(Real.log x)^3 ≤ x^((1-α)/4)) (hr : 2 ≤ x^((1-α)/4)) :
    (1-α)/2*Real.log x ≤ Real.log ((K:ℝ)+1) - Real.log L := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < Real.log x := Real.log_pos hx
  have hj : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have h1 : 1 ≤ x^α := Real.one_le_rpow hx.le (by linarith)
  have hu := Real.log_le_log hj (show (L:ℝ) ≤ 2*x^α by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hx0] at hu
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hr
  have h3 := Real.log_le_log (by positivity) hh
  rw [Real.log_rpow hx0] at h2 h3
  have h4 := Real.log_le_log (by positivity) hk.le
  rw [Real.log_div hx0.ne' (by positivity)] at h4
  linarith only [hu,h2,h3,h4]

theorem mass_gain (hN : 1 < (N:ℝ)) (ha : α < 1) (hL : 1 ≤ L)
    (hd : (1-α)/2*Real.log N ≤ Real.log ((K:ℝ)+1) - Real.log L) :
    L ≤ K ∧
    2 * (gain α * N * Real.log N ^ 3) ≤
      4/10*(N:ℝ)*(Real.log N / 32)^2 * (∑ j ∈ Icc L K,(j:ℝ)⁻¹) := by
  have hp : 0 < Real.log N := Real.log_pos hN
  have hc : 0 < 1-α := by linarith
  have hLK : L ≤ K := by
    have hh : Real.log L < Real.log ((K:ℝ)+1) :=
      sub_pos.mp (lt_of_lt_of_le (by positivity) hd)
    have hh' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh
    exact Nat.le_of_lt_succ (by exact_mod_cast hh')
  refine ⟨hLK,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd.trans (log_mass hL hLK))
    (by positivity : (0:ℝ) ≤ 4/10*(N:ℝ)*(Real.log N / 32)^2))
  exact le_of_eq (by unfold gain; ring)

end Risk
end

end TriangleMoments
