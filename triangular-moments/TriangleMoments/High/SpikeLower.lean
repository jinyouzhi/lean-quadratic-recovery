import TriangleMoments.High.SpikeRead
import TriangleMoments.High.StepLower
import TriangleMoments.High.Central

/-!
A finite obstruction to every triangular linear rule, including biased rules.
The first N isolated samples force grid accuracy. One further isolated sample
at site 1 reads an alternating residue, bounding the filter at -1.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N : ℕ} {q B R : ℝ} {P : Filters}

/-- A uniform grid perturbation B costs at most B·8^N at the extrapolation
point. The correction does not require an unbiased filter. -/
theorem step_approximate (hN : 3 ≤ N) (p : ℝ[X]) (hp : p.natDegree < N) (hB : 0 ≤ B)
    (he : ∀ i ∈ Icc 1 N, |p.eval ((i:ℝ)/N) - (if 2*i ≤ N then 1 else 0)| ≤ B) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      |p.eval (-1)| + B*8^N + 1 := by
  let f (i : ℕ) := p.eval ((i:ℝ)/N) - (if 2*i ≤ N then 1 else 0)
  let E := grid N 0 f
  have hk : 0 < N := by omega
  have hd : (p - E).natDegree < N := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    exact max_lt hp (lt_of_le_of_lt (grid_order N 0 f) (by unfold order; omega))
  have hh (i : ℕ) (hi : i ∈ Icc 1 N) :
      (p - E).eval ((i:ℝ)/N) = if 2*i ≤ N then 1 else 0 := by
    have hmid : Moments.midpoint N 0 i = (i:ℝ)/N := by
      simp only [Moments.midpoint, Nat.cast_zero, add_zero]
      exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
    have hdi : i ∈ Moments.diag N 0 := by simpa [Moments.diag] using hi
    have hi' := grid_eval hk hdi f
    rw [hmid] at hi'
    rw [eval_sub, show E.eval ((i:ℝ)/N) = f i from hi']
    exact sub_sub_cancel _ _
  have hc : (((2*N).choose (order N 0)):ℝ) ≤ 2^(2*N) := by
    exact_mod_cast Nat.choose_le_two_pow (2*N) (order N 0)
  have hE : |E.eval (-1)| ≤ B*8^N := by
    apply (mass_eval E (by norm_num : |(-1:ℝ)| ≤ 1)).trans
    have hf (i : ℕ) (hi : i ∈ Moments.diag N 0) : |f i| ≤ B :=
      he i (by simpa [Moments.diag] using hi)
    apply (grid_mass hk f hf).trans
    calc
      _ ≤ B * 2^(2*N) * 2^N := mul_le_mul (mul_le_mul_of_nonneg_left hc hB)
        (pow_le_pow_right₀ (by norm_num) (by unfold order; omega)) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← pow_add, show 2*N+N = 3*N by omega, pow_mul,
          show (2:ℝ)^3 = 8 by norm_num]
  apply (step_lower hN _ hd hh).trans
  rw [eval_sub]
  exact add_le_add_left ((abs_sub _ _).trans (add_le_add_right hE _)) _

private lemma spike_powers (hN : 16 ≤ N) :
    (N:ℝ)*8^N ≤ (N:ℝ)^N ∧ 256*(N:ℝ) ≤ (8:ℝ)^N := by
  have ht : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  constructor
  · calc
      _ ≤ 2^N * (8:ℝ)^N := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (16:ℝ)^N := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) N
  · calc
      _ ≤ 256*(2:ℝ)^N := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = (2:ℝ)^(8+N) := by rw [pow_add]; norm_num
      _ ≤ (2:ℝ)^(3*N) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num


private lemma spike_combine (hN : 16 ≤ N) (hq : 0 < q) (hp : finiteOrders N P)
    (he : ∀ i ∈ Icc 1 N, spikeTest N q P R i 1)
    (hminus : (N:ℝ)*q * |(P 0).eval (-1)| ≤ 18 * R) : q * 8^N ≤ 4864 * R := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 ≤ R := by
    have hpos : 0 ≤ (N:ℝ)*q * |(P 0).eval (-1)| := by positivity
    linarith
  let B := R/(q*(N:ℝ)^N)
  have hB : 0 ≤ B := by unfold B; positivity
  have hgrid (i : ℕ) (hi : i ∈ Icc 1 N) :
      |(P 0).eval ((i:ℝ)/N) - (if 2*i ≤ N then 1 else 0)| ≤ B := by
    unfold B
    rw [le_div_iff₀' (by positivity)]
    exact spike_integral hi hq hp (he i hi)
  have hd : (P 0).natDegree < N := by simpa using hp 0 (by omega)
  have hs := step_approximate (by omega) (P 0) hd hB hgrid
  have hb := central_product_lower (N:=N) (by omega)
  obtain ⟨h₁,h₂⟩ := spike_powers hN
  have hcost : (N:ℝ)*q*(B*8^N) ≤ R := by
    calc
      _ = B*q*((N:ℝ)*8^N) := by ring
      _ ≤ B*q*(N:ℝ)^N := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = R := by unfold B; field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N:ℝ)*q),
    mul_le_mul_of_nonneg_left hb hq.le, mul_le_mul_of_nonneg_left h₂ hq.le, hminus, hcost]

/-- A single menu of N+1 probes works simultaneously for all finite
linear estimators. The extra multiplier is independent of q and P. -/
theorem spike_finite_lower {N : ℕ} (hN : 16 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 2 ∧ ∀ {q R : ℝ} {P : Filters}, 0 < q → finiteOrders N P →
      (∀ i ∈ Icc 1 N, spikeTest N q P R i 1) → spikeTest N q P R 1 c →
      q*8^N ≤ 4864*R := by
  obtain ⟨c,v,hc,hc',hv,_,ha⟩ := alternating_round (N:=N) (by omega)
  refine ⟨c,hc,hc',?_⟩
  intro q R P hq hp he he'
  exact spike_combine hN hq hp he
    (spike_alternating (by omega) hq hp hc hc' hv ha (he 1 (mem_Icc.mpr (by omega))) he')

theorem spike_linear_lower_4864 {N : ℕ} {q R : ℝ} {P : Filters}
    (hN : 16 ≤ N) (hq : 0 < q) (hp : finiteOrders N P)
    (h : ∀ a : Signal, (∀ i ∈ Icc 1 N, |a i| ≤ Real.sqrt (2*q*(N:ℝ)^N)) →
      |linearRule N q P (record N q a) - triangular N a| ≤ R) :
    q*8^N ≤ 4864*R := by
  obtain ⟨c,_,hc,he⟩ := spike_finite_lower hN
  have hh (i : ℕ) (d : ℝ) (hd : d ≤ 2) : spikeTest N q P R i d := by
    apply h
    intro j _
    by_cases hj : j = i
    · rw [spike, ite_eq_left hj, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hd
        (by positivity : 0 ≤ q*(N:ℝ)^N)).trans_eq (by ring))
    · rw [spike, ite_eq_right hj, abs_zero]
      exact Real.sqrt_nonneg _
  exact he hq hp (fun i _ => hh i 1 (by norm_num)) (hh 1 c hc)

theorem spike_linear_lower {N : ℕ} {q R : ℝ} {P : Filters}
    (hN : 16 ≤ N) (hq : 0 < q) (hp : finiteOrders N P)
    (h : ∀ a : Signal, (∀ i ∈ Icc 1 N, |a i| ≤ Real.sqrt (2*q*(N:ℝ)^N)) →
      |linearRule N q P (record N q a) - triangular N a| ≤ R) :
    q*8^N ≤ 10000*R := by
  have hs := spike_linear_lower_4864 hN hq hp h
  linarith only [hs,show 0 ≤ q*8^N by positivity]

end TriangleMoments.LagInterpolation
end
