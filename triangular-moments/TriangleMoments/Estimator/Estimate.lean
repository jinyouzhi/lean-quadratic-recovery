import TriangleMoments.Observation
import TriangleMoments.Estimator.Mass

namespace TriangleMoments

/-!
A symmetric polynomial weight evaluates from the moments along the
nonnegative lags. Its diagonal occurs once and every other lag twice.
The same formula applied to the scaled codes controls the rounding error.
-/
noncomputable section
namespace Windows
open Finset Moments FixedGrid

def weighted (a : Signal) (N : ℕ) (p : Polynomial ℝ) :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
    p.eval (((i:ℝ)+j)/(2*N)) * (a i * a j)

private def mult (k : ℕ) : ℝ := if k = 0 then 1 else 2

private lemma move (N : ℕ) {i : ℕ} (hi : i ∈ Icc 1 N) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Icc 1 N, if i ≤ j then mult (j-i) * f i j else 0) =
    ∑ k ∈ range N, if i ≤ N-k then mult k * f i (i+k) else 0 := by
  have h := mem_Icc.mp hi
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (fun j => j-i) (fun k => i+k)
  · intro j hj
    simp only [mem_filter, mem_Icc, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_filter, mem_Icc, mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro k _
    omega
  · intro j hj
    rw [Nat.add_sub_of_le (mem_filter.mp hj).2]

private lemma split_lags (N : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j) =
    ∑ k ∈ range N, mult k * ∑ i ∈ Moments.diag N k, f i (i+k) := by
  let U := fun i j => if i ≤ j then f i j else 0
  let V := fun i j => if i < j then f i j else 0
  have he (i j : ℕ) : f i j = U i j + V j i := by
    by_cases h : i ≤ j
    · simp [U, V, h, not_lt.mpr h]
    · simp [U, V, h, lt_of_not_ge h, hs j i]
  have hm (i j : ℕ) :
      U i j + V i j = if i ≤ j then mult (j-i) * f i j else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [U, V, h, h.le, mult, Nat.sub_ne_zero_of_lt h, two_mul]
    · simp [U, V, h, mult]
    · simp [U, V, not_le.mpr h, not_lt.mpr h.le]
  calc
    _ = (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, U i j) +
          ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, V j i := by
      simp_rw [he, sum_add_distrib]
    _ = ∑ i ∈ Icc 1 N, ∑ k ∈ range N,
          if i ≤ N-k then mult k * f i (i+k) else 0 := by
      rw [sum_comm (f:=fun i j => V j i), ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_add_distrib]
      simp_rw [hm]
      exact move N hi f
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have h : (Icc 1 N).filter (fun i => i ≤ N-k) = Moments.diag N k := by
        ext i
        simp only [Moments.diag, mem_filter, mem_Icc]
        omega
      rw [← sum_filter, h, mul_sum]

private def decode (N : ℕ) (p : Polynomial ℝ) (X : Kernel) : ℝ :=
  ∑ k ∈ range N, mult k * ∑ s ∈ p.support, p.coeff s * (N * X s k)

private lemma exact_weight {N : ℕ} (hN : 3 ≤ N) (a : Signal) (p : Polynomial ℝ) :
    weighted a N p = decode N p (data N a) := by
  let f := fun i j : ℕ => p.eval (((i:ℝ)+j)/(2*N)) * (a i * a j)
  have hs (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [add_comm (i:ℝ), mul_comm (a i)]
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j) = _
  rw [split_lags N f hs, decode]
  refine sum_congr rfl fun k _ => congrArg (mult k * ·) ?_
  have hm (i : ℕ) : f i (i+k) =
      ∑ s ∈ p.support, p.coeff s * (Moments.midpoint N k i ^ s * a i * a (i+k)) := by
    have he : ((i:ℝ)+(↑(i+k) : ℝ))/(2*N) = Moments.midpoint N k i := by
      rw [Moments.midpoint, Nat.cast_add]
      ring
    unfold f
    rw [he, Polynomial.eval_eq_sum, Polynomial.sum_def, sum_mul]
    exact sum_congr rfl fun s _ => by ring
  simp_rw [hm]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, data, mul_div_cancel₀ _ hn.ne']

private lemma round_one {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |q * (rnd (x/q) : ℝ) - x| ≤ q/2 := by
  have he : |(rnd (x/q) : ℝ) - x/q| ≤ 1/2 := by
    rw [rnd, abs_le]
    constructor <;> linarith only [Int.floor_le (x/q+1/2), Int.lt_floor_add_one (x/q+1/2)]
  calc
    _ = q * |(rnd (x/q) : ℝ) - x/q| := by
      rw [← abs_of_pos hq, ← abs_mul, mul_sub, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hq.le).trans_eq (by ring)

private lemma decode_error (N : ℕ) (p : Polynomial ℝ) {q : ℝ}
    {X Y : Kernel} (h : ∀ s k, |X s k - Y s k| ≤ q/2) :
    |decode N p X - decode N p Y| ≤ (N:ℝ)^2*q*CutKernel.mass p := by
  have hl (k : ℕ) : |mult k| ≤ 2 := by
    unfold mult
    split <;> norm_num
  rw [decode, decode, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range N, (N:ℝ)*q*CutKernel.mass p := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sub, abs_mul, ← sum_sub_distrib]
      calc
        _ ≤ 2 * ∑ s ∈ p.support,
            |p.coeff s * (N * X s k) - p.coeff s * (N * Y s k)| :=
          mul_le_mul (hl k) (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
        _ ≤ 2 * ∑ s ∈ p.support, |p.coeff s| * ((N:ℝ)*(q/2)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (by norm_num)
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h s k) (Nat.cast_nonneg N)) (abs_nonneg _)
        _ = _ := by rw [← sum_mul, CutKernel.mass]; ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The same deterministic estimator works for every real input signal. -/
theorem implement {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq : 0 < q) (p : Polynomial ℝ) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - weighted a N p| ≤ (N:ℝ)^2*q*CutKernel.mass p := by
  refine ⟨fun c => decode N p (fun s k => q * (c s k : ℝ)), fun a => ?_⟩
  rw [exact_weight hN]
  exact decode_error N p (q:=q) fun s k => round_one hq (data N a s k)

end Windows
end

end TriangleMoments
