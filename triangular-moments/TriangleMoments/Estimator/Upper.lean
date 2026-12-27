import TriangleMoments.Estimator.Bias

namespace TriangleMoments

/-! A nonasymptotic upper bound for every fixed-point bit budget. -/
noncomputable section
namespace Risk
open Windows Moments FixedGrid CutKernel Windows Approximation
variable {N b : ℕ}

def factor (N b : ℕ) := 1+Real.log (1+(N:ℝ)/(1+b:ℝ))
def upper (N b : ℕ) := 65536*(N:ℝ)*Real.log (2*N)^2*factor N b

theorem factor_ge (N b : ℕ) : 1 ≤ factor N b := by
  unfold factor
  exact le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem large_budget (hN : 3 ≤ N) :
    1 ≤ budget N := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1/2 ≤ Real.log (2*N) :=
    lo_log2.trans (Real.log_le_log (by norm_num) (by linarith))
  unfold budget
  apply le_trans (b:=(2048:ℝ)*3*(1/2)^2)
  · norm_num
  gcongr

theorem low_bits (hN : 3 ≤ N) (h : ¬ (64 ≤ b ∧ 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2)) :
    1 + Real.log (1+(N:ℝ)) ≤ 16*factor N b := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1 ≤ Real.sqrt N := by exact Real.one_le_sqrt.mpr (by linarith)
  have hx : 0 < Real.sqrt N := by linarith
  have hl : Real.log N ≤ 2*Real.sqrt N := by
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_sqrt (by positivity)] at h1
    linarith
  have hb : 1+(b:ℝ) ≤ 64*Real.sqrt N := by
    by_cases h' : 64 ≤ b
    · have he := lt_of_not_ge fun he => h ⟨h',he⟩
      linarith only [hr,hl,he,mul_le_mul_of_nonneg_left lo_log2 (Nat.cast_nonneg (α:=ℝ) b)]
    have : (b:ℝ) ≤ 63 := by exact_mod_cast (show b ≤ 63 by omega)
    linarith
  let x := 1+(N:ℝ)/(1+b:ℝ)
  have h1 : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have hpos : 0 < x := by linarith
  have hs : Real.sqrt N ≤ 64*x := by
    have he : Real.sqrt N ≤ 64*((N:ℝ)/(1+b:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_left hb hx.le).trans
      rw [← mul_assoc,mul_comm (Real.sqrt N),mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    unfold x
    linarith
  have hu : 1+(N:ℝ) ≤ 2*(64*x)^2 := by
    have hh := pow_le_pow_left₀ hx.le hs 2
    rw [Real.sq_sqrt (by positivity)] at hh
    linarith
  have he := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) hpos.ne',show (64:ℝ)=2^6 by norm_num,Real.log_pow] at he
  push_cast at he
  change _ ≤ 16*(1+Real.log x)
  linarith only [he,hi_log2,Real.log_nonneg h1]

theorem estimator_of_energy (hN : 3 ≤ N) (b : ℕ) :
    ∃ E : Codes → ℝ, ∀ a : Signal, Windows.LogEnergy N a →
      |E (record N ((1/2)^b) a) - triangular N a| ≤ upper N b := by
  have val : upper N b = budget N * (32 * factor N b) := by
    unfold upper budget
    ring
  have hF := factor_ge N b
  have hB := budget_nonneg N
  by_cases h : 64 ≤ b ∧ 6*Real.log (N:ℝ) ≤ (b:ℝ)*Real.log 2
  · obtain ⟨n,hn,ho,hn',hb⟩ := bit_choice hN h.1 h.2
    obtain ⟨E,hE⟩ := implement hN (by positivity : 0 < (1/2:ℝ)^b) (cut n)
    refine ⟨E,fun a ha => ?_⟩
    have h1 := (hE a).trans
      ((mul_le_mul_of_nonneg_left (mass_cut hn (Z_ge hn ho)) (by positivity)).trans hb)
    have h2 := (bias hN ha hn ho).trans (mul_le_mul_of_nonneg_left
      (log_control hN hn hn') hB)
    have h3 : 1 ≤ budget N * factor N b := one_le_mul_of_one_le_of_one_le (large_budget hN) hF
    apply (abs_sub_le _ (weighted a N (cut n)) _).trans
    rw [val]
    change _ ≤ budget N * (16 * factor N b) at h2
    linarith only [h1,h2,h3]
  refine ⟨fun _ => 0,fun a ha => ?_⟩
  have he := log_modulus ha 0 (by omega)
  have h0 : S a N 0 = 0 := by simp [S]
  rw [h0,Nat.dist_zero_left] at he
  have ht : triangular N a = S a N N := total_eq a N
  rw [ht,val]
  exact he.trans (mul_le_mul_of_nonneg_left ((low_bits hN h).trans (by linarith only [hF])) hB)

theorem estimator (hN : 3 ≤ N) (b : ℕ) :
    ∃ E : Codes → ℝ, ∀ a : Signal, Model.Admissible N a →
      |E (record N ((1/2)^b) a) - triangular N a| ≤ upper N b := by
  obtain ⟨E, hE⟩ := estimator_of_energy hN b
  exact ⟨E, fun a ha => hE a ha.2.2.2⟩

end Risk
end

end TriangleMoments
