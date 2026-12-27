import TriangleMoments.High.Probe
import TriangleMoments.High.Defect

/-! From errors on actual balanced inputs to normalized row equations.
The same scale m works simultaneously at all orders, without random noise. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N i j k m : ℕ} {P : Filters} {q ρ : ℝ}

def response (N : ℕ) (P : Filters) (i j m : ℕ) : ℝ :=
  applyRow (P 0) (digits m (group0 N i j)) +
  applyRow (P (j-i)) (digits m (group1 N i j))

def targetPair (N i j : ℕ) : ℝ := triangular N (pair i j 1)

def probeBounds (N : ℕ) (P : Filters) (ρ : ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ N → ∀ m : ℕ, (m:ℝ) ≤ 2*(2*(N:ℝ))^N →
    |response N P i j m - m * targetPair N i j| ≤ ρ

private lemma read_pair (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (hq : 0 < q) {u : ℝ} (hu : u^2 = N*q*m) :
    readCode N P (record N q (pair i j u)) = response N P i j m := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key (x : ℝ) : u^2 / N * x / q = m*x := by rw [hu]; field_simp
  let c := record N q (pair i j u)
  have h0 (s k : ℕ) (hk : k ≠ 0) (hk' : k ≠ j-i) : c s k = 0 := by
    unfold c record
    rw [pair_data hi hij hj,ite_eq_right hk,ite_eq_right hk',mul_zero,zero_div]
    norm_num [rnd]
  have hsub : ({0,j-i} : Finset ℕ) ⊆ range N :=
    insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
  change (∑ k ∈ range N, applyRow (P k) (fun s => c s k)) = _
  rw [← sum_subset hsub (by
    intro k _ hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [applyRow, fun s => h0 s k hk.1 hk.2]),sum_pair (by omega)]
  unfold response
  apply congrArg₂ (· + ·)
  · apply congrArg (applyRow (P 0))
    funext s
    simp only [c,record,pair_data hi hij hj,ite_true,key,digits,group0]
  · apply congrArg (applyRow (P (j-i)))
    funext s
    simp only [c,record,pair_data hi hij hj,ite_eq_right (by omega : j-i ≠ 0),
      ite_true,key,digits,group1]

theorem bounds_from_model (hN : 3 ≤ N) (hq : 0 < q) (hscale : 8*N*q*(2*(N:ℝ))^N ≤ 1)
    (h : ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) - triangular N a| ≤ (N:ℝ)*q*ρ) :
    probeBounds N P ρ := by
  intro i j hi hij hj m hm
  let u := Real.sqrt ((N:ℝ)*q*m)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : u^2 = (N:ℝ)*q*m := Real.sq_sqrt (by positivity)
  have hb : |u| ≤ 1/2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    linarith only [hscale,mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ N*q by positivity)]
  have he := h _ (pair_ok hi hij hj hN hb)
  have ht : triangular N (pair i j u) = (N:ℝ)*q*(m*targetPair N i j) := by
    rw [pair_tri hi hij hj,hu,targetPair,pair_tri hi hij hj]
    ring
  rw [linearRule, read_pair hi hij hj hq hu,ht,← mul_sub,abs_mul,abs_of_pos
    (show (0:ℝ) < N*q by positivity)] at he
  exact le_of_mul_le_mul_left he (by positivity)

private lemma row_defect (p : ℝ[X]) (g : ℕ → ℝ) (m : ℕ) :
    applyRow p (digits (2*m) g) - 2*applyRow p (digits m g) =
    applyRow p (defect m g) := by
  rw [applyRow,applyRow,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl (fun s _ => ?_)
  unfold defect
  ring

theorem controlled_of_bounds (hb : probeBounds N P ρ) : controlled N P ρ := by
  intro i j hi hij hj m hm
  have hl : 0 ≤ (2*(N:ℝ))^N := by positivity
  have h₁ := abs_le.mp (hb i j hi hij hj m (by linarith))
  have h₂ := abs_le.mp (hb i j hi hij hj (2*m) (by push_cast; linarith))
  unfold response at h₁ h₂
  push_cast at h₂
  rw [← row_defect,← row_defect,abs_le]
  constructor <;> linarith only [h₁,h₂]

end TriangleMoments.LagInterpolation
end
