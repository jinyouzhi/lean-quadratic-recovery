import TriangleMoments.High.BalancedLinear

/-! Complex evaluations controlled by the absolute coefficient mass and
by the oscillation estimates from balanced probes. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset CutKernel

private lemma expand_disk (p : ℝ[X]) (z : ℂ) :
    aeval z p = ∑ s ∈ p.support, (p.coeff s : ℂ)*z^s := by
  rw [aeval_def,eval₂_eq_sum,Polynomial.sum_def]
  rfl

theorem disk_mass (p : ℝ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖aeval z p‖ ≤ mass p := by
  rw [expand_disk,mass]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma disk_osc (p : ℝ[X]) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖aeval z p - aeval w p‖ ≤ 2*osc p := by
  rw [expand_disk,expand_disk,← sum_sub_distrib,osc,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  by_cases hs : s = 0
  · simp [hs]
  rw [ite_eq_right hs,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow]
  linarith only [pow_le_one₀ (norm_nonneg _) hz (n:=s),pow_le_one₀ (norm_nonneg _) hw (n:=s)]

private lemma adjacent_aeval (N : ℕ) (P : Filters) (z : ℂ) :
    aeval z (adjacentPoly N P) =
      (polarity N:ℂ) * (aeval (z/N) (P 0) + aeval ((z+1)/N) (P 0) -
        aeval ((2*z+1)/(2*N)) (P 1)) := by
  simp only [adjacentPoly,map_mul,map_add,map_sub,map_one,aeval_C,aeval_comp,aeval_X,
    map_inv₀,map_natCast,map_ofNat,div_eq_inv_mul]
  rfl

private lemma disk_ratios {N : ℕ} (hn : 0 < (N:ℝ)) {z : ℂ}
    (hz : ‖z‖ ≤ N) (hz' : ‖z+1‖ ≤ N) :
    ‖z/N‖ ≤ 1 ∧ ‖(z+1)/N‖ ≤ 1 ∧ ‖(2*z+1)/(2*N)‖ ≤ 1 := by
  simp only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_two,div_le_one hn,
    div_le_one (by positivity : 0 < 2*(N:ℝ))]
  refine ⟨hz,hz',?_⟩
  rw [show 2*z+1=z+(z+1) by ring,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hz hz')

variable {N : ℕ} {P : Filters} {ρ : ℝ}

private lemma disk_diff (hN : 32 ≤ N) (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    {z : ℂ} (hz : ‖z‖ ≤ N) (hz' : ‖z+1‖ ≤ N) :
    ‖aeval z (adjacentPoly N P) - aeval (1:ℂ) (adjacentPoly N P)‖ ≤ 30*ρ := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  obtain ⟨a,b,c⟩ := disk_ratios hn' hz hz'
  obtain ⟨u,v,w⟩ := disk_ratios hn' (z:=1) (by rw [norm_one]; linarith)
    (by rw [one_add_one_eq_two,Complex.norm_two]; linarith)
  have ha := disk_osc (P 0) a u
  have hb' := disk_osc (P 0) b v
  have hc := disk_osc (P 1) c w
  have hd := controlled_of_bounds hb
  have h0 := first_osc hN hp hd
  have h1 := second_osc hN hp hd
  have hsig : ‖(polarity N:ℂ)‖ = 1 := by unfold polarity; split <;> norm_num
  have diff (a b c u v w : ℂ) : a+b-c-(u+v-w) = (a-u)+(b-v)-(c-w) := by ring
  rw [adjacent_aeval,adjacent_aeval,← mul_sub,norm_mul,hsig,one_mul,diff]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith only [ha,hb',hc,h0,h1]

/-- Bounds on balanced probes control the adjacent polynomial throughout
the intersection of the two closed disks of radius N centered at 0 and -1. -/
theorem adjacent_disk (hN : 32 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) {z : ℂ} (hz : ‖z‖ ≤ N) (hz' : ‖z+1‖ ≤ N) :
    ‖aeval z (adjacentPoly N P)‖ ≤ 31*ρ := by
  have he := adjacent_near (by omega : 3 ≤ N) hp hb 1 (mem_Icc.mpr (by omega))
  rw [ite_eq_right (by omega : 1 ≠ N/2),Nat.cast_one,sub_zero] at he
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have he' := he.trans (div_le_self hr
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*N) (n:=N)))
  have ha : ‖aeval (1:ℂ) (adjacentPoly N P)‖ ≤ ρ := by
    have heq : aeval (1:ℂ) (adjacentPoly N P) = Complex.ofReal ((adjacentPoly N P).eval 1) := by
      rw [← Complex.ofReal_one]
      exact Polynomial.aeval_ofReal _ _
    rwa [heq,Complex.norm_real,Real.norm_eq_abs]
  have hd := disk_diff hN hp hb hz hz'
  have ht := norm_add_le (aeval z (adjacentPoly N P) - aeval (1:ℂ) (adjacentPoly N P))
    (aeval (1:ℂ) (adjacentPoly N P))
  rw [sub_add_cancel] at ht
  linarith only [hd,ht,ha]

end TriangleMoments.LagInterpolation
end
