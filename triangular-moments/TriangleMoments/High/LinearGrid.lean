import TriangleMoments.High.LagStability
import TriangleMoments.High.Alternating

/-! Finite linear estimation with the actual rounded integers.
Each lag has its own coefficient polynomial. Multiplication by Nq
is a normalization, with all real coefficients allowed. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid CutKernel

abbrev Filters := ℕ → ℝ[X]

def finiteOrders (N : ℕ) (P : Filters) : Prop :=
  ∀ k < N, (P k).natDegree < N-k

def applyRow (p : ℝ[X]) (f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ p.support, p.coeff s * f s

/-- Sum the entries with their linear coefficients, in normalized units. -/
def readCode (N : ℕ) (P : Filters) (c : Codes) : ℝ :=
  ∑ k ∈ range N, applyRow (P k) (fun s => c s k)

def linearRule (N : ℕ) (q : ℝ) (P : Filters) (c : Codes) : ℝ :=
  (N:ℝ)*q * readCode N P c

variable {N i j s k : ℕ} {P : Filters} {q ρ : ℝ}

theorem finiteOrders.low (h : finiteOrders N P) (hk : k < N) (hs : s ∈ (P k).support) :
    s+k < N := by
  have := lt_of_le_of_lt (le_natDegree_of_ne_zero (mem_support_iff.mp hs)) (h k hk)
  omega

theorem readCode_congr (h : finiteOrders N P) {c d : Codes}
    (eq : ∀ s k, s+k < N → c s k = d s k) : readCode N P c = readCode N P d := by
  refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
  dsimp only
  rw [eq s k (h.low (mem_range.mp hk) hs)]

/-- Every triangular array of real weights is represented by such a family. -/
theorem filters_of_weights (N : ℕ) (W : Kernel) :
    ∃ P, finiteOrders N P ∧ ∀ c : Codes, readCode N P c =
      ∑ k ∈ range N, ∑ s ∈ range (N-k), W s k * c s k := by
  let P : Filters := fun k => ∑ s ∈ range (N-k), C (W s k) * X^s
  have h : finiteOrders N P := by
    intro k hk
    apply Nat.lt_of_le_of_lt _ (by omega : N-k-1 < N-k)
    apply natDegree_sum_le_of_forall_le
    intro s hs
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    have := mem_range.mp hs
    omega
  refine ⟨P,h,fun c => ?_⟩
  apply sum_congr rfl
  intro k hk
  have hs : (P k).support ⊆ range (N-k) := by
    intro s hs
    exact mem_range.mpr (lt_of_le_of_lt (le_natDegree_of_ne_zero
      (mem_support_iff.mp hs)) (h _ (mem_range.mp hk)))
  rw [applyRow,sum_subset hs (by
    intro s _ hn
    rw [notMem_support_iff.mp hn,zero_mul])]
  apply sum_congr rfl
  intro s hs'
  simp [P,coeff_C_mul,coeff_X_pow,hs']

/-- Coefficient mass excluding the constant term. It is controlled by
the response to integral multiples of the squared amplitude. -/
def osc (p : ℝ[X]) := ∑ s ∈ p.support, if s = 0 then 0 else |p.coeff s|

theorem osc_nonneg (p : ℝ[X]) : 0 ≤ osc p :=
  sum_nonneg (fun _ _ => by split <;> simp)

theorem applyRow_eval (p : ℝ[X]) (x : ℝ) :
    applyRow p (fun s => x^s) = p.eval x := by
  rw [eval_eq_sum,Polynomial.sum_def]
  rfl

theorem applyRow_osc (p : ℝ[X]) (f : ℕ → ℝ)
    (h0 : f 0 = 0) (hb : ∀ s ∈ p.support, |f s| ≤ 2) :
    |applyRow p f| ≤ 2*osc p := by
  rw [applyRow,osc,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  by_cases he : s = 0
  · simp [he,h0]
  rw [ite_eq_right he, abs_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)

theorem osc_eval (p : ℝ[X]) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |p.eval x - p.eval y| ≤ 2*osc p := by
  rw [← applyRow_eval,← applyRow_eval,applyRow,applyRow,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply applyRow_osc p (fun s => x^s-y^s) (by simp)
  intro s _
  apply (abs_sub _ _).trans
  rw [abs_pow,abs_pow]
  linarith only [pow_le_one₀ (abs_nonneg _) hx (n:=s),
    pow_le_one₀ (abs_nonneg _) hy (n:=s)]

theorem mass_eval (p : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |p.eval x| ≤ mass p := by
  rw [← applyRow_eval,applyRow,mass]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

def direction (p : ℝ[X]) (s : ℕ) : ℝ := if p.coeff s < 0 then -1 else 1

theorem abs_direction (p : ℝ[X]) (s : ℕ) : |direction p s| = 1 := by
  unfold direction
  split <;> norm_num

theorem applyRow_sign (p : ℝ[X]) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hσ : ∀ s ∈ p.support, 1 ≤ s → f s = direction p s) :
    applyRow p f = osc p := by
  refine sum_congr rfl fun s hs => ?_
  by_cases he : s = 0
  · simp [he,h0]
  rw [ite_eq_right he,hσ s hs (by omega),direction]
  split
  · rw [abs_of_neg (by assumption)]
    ring
  · rw [abs_of_nonneg (le_of_not_gt (by assumption)),mul_one]

end TriangleMoments.LagInterpolation
end
