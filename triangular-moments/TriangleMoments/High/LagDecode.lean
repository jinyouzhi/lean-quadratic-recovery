import TriangleMoments.High.LagGrid
import TriangleMoments.Observation

/-!
Folding a square array to its upper triangle maps an arbitrary quadratic
form to nonnegative lags. A different interpolation polynomial is used at
each lag. No bounds on the signal enter the decoder or its error estimate.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments FixedGrid CutKernel

variable {N k : ℕ} {q B : ℝ}

/-- A real quadratic statistic. The weights need not be symmetric. -/
def quadratic (N : ℕ) (f : ℕ → ℕ → ℝ) (a : Signal) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j * (a i * a j)

/-- Combine both orientations at positive lag, counting diagonal entries once. -/
def folded (f : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  f i (i+k) + if k = 0 then 0 else f (i+k) i

private lemma move (N : ℕ) {i : ℕ} (hi : i ∈ Icc 1 N) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Icc 1 N, if i ≤ j then f (j-i) i else 0) =
    ∑ k ∈ range N, if i ≤ N-k then f k i else 0 := by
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
  · intro j _
    rfl

private lemma split_lags (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j) =
    ∑ k ∈ range N, ∑ i ∈ Moments.diag N k, folded f k i := by
  let U := fun i j => if i ≤ j then f i j else 0
  let V := fun i j => if i < j then f j i else 0
  have he (i j : ℕ) : f i j = U i j + V j i := by
    by_cases h : i ≤ j
    · simp [U, V, h, not_lt.mpr h]
    · simp [U, V, h, lt_of_not_ge h]
  have hm (i j : ℕ) :
      U i j + V i j = if i ≤ j then folded f (j-i) i else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [U, V, h, h.le, folded, Nat.sub_ne_zero_of_lt h, Nat.add_sub_of_le h.le]
    · simp [U, V, h, folded]
    · simp [U, V, not_le.mpr h, not_lt.mpr h.le]
  calc
    _ = (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, U i j) +
          ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, V j i := by
      simp_rw [he, sum_add_distrib]
    _ = ∑ i ∈ Icc 1 N, ∑ k ∈ range N,
          if i ≤ N-k then folded f k i else 0 := by
      rw [sum_comm (f:=fun i j => V j i), ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_add_distrib]
      simp_rw [hm]
      exact move N hi (folded f)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have h : (Icc 1 N).filter (fun i => i ≤ N-k) = Moments.diag N k := by
        ext i
        simp only [Moments.diag, mem_filter, mem_Icc]
        omega
      rw [← sum_filter,h]

theorem quadratic_lags (N : ℕ) (f : ℕ → ℕ → ℝ) (a : Signal) :
    quadratic N f a =
      ∑ k ∈ range N, ∑ i ∈ Moments.diag N k, folded f k i * (a i * a (i+k)) := by
  rw [quadratic, split_lags]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  unfold folded
  split <;> ring

private lemma folded_le {f : ℕ → ℕ → ℝ}
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) :
    ∀ i ∈ Moments.diag N k, |folded f k i| ≤ 2*B := by
  intro i hi
  have ht := mem_Icc.mp hi
  have hu : i ∈ Icc 1 N := mem_Icc.mpr (by omega)
  have hv : i+k ∈ Icc 1 N := mem_Icc.mpr (by omega)
  rw [folded, two_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add (hf _ hu _ hv) ?_
  split
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hf _ hu _ hv)
  · exact hf _ hv _ hu

/-- Apply a single polynomial to the measured entries of one lag. -/
def readLag (N k : ℕ) (p : Polynomial ℝ) (X : Kernel) : ℝ :=
  ∑ s ∈ p.support, p.coeff s * (N * X s k)

/-- Linear reconstruction in the unrounded or rescaled moment array. -/
def decode (N : ℕ) (f : ℕ → ℕ → ℝ) (X : Kernel) : ℝ :=
  ∑ k ∈ range N, readLag N k (grid N k (folded f k)) X

private lemma readLag_exact (hk : k < N) (f : ℕ → ℝ) (a : Signal) :
    readLag N k (grid N k f) (data N a) =
      ∑ i ∈ Moments.diag N k, f i * (a i * a (i+k)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [readLag]
  simp_rw [data, mul_div_cancel₀ _ hn.ne', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he := grid_eval hk hi f
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at he
  rw [← he, sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem decode_exact (N : ℕ) (f : ℕ → ℕ → ℝ) (a : Signal) :
    decode N f (data N a) = quadratic N f a := by
  rw [decode,quadratic_lags]
  exact sum_congr rfl fun _ hk => readLag_exact (mem_range.mp hk) _ _

private lemma readLag_error (N k : ℕ) (p : Polynomial ℝ)
    {X Y : Kernel} (h : ∀ s, |X s k - Y s k| ≤ q/2) :
    |readLag N k p X - readLag N k p Y| ≤ mass p * ((N:ℝ)*(q/2)) := by
  rw [readLag, readLag, ← sum_sub_distrib, mass, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h s) (Nat.cast_nonneg N)) (abs_nonneg _)

/-- Total noise amplification before summing the binomial envelope.
Only errors on lags k < N are needed. -/
theorem decode_error (hq : 0 ≤ q) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B)
    {X Y : Kernel} (h : ∀ s, ∀ k < N, |X s k - Y s k| ≤ q/2) :
    |decode N f X - decode N f Y| ≤
      (N:ℝ)*q*B * ∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k) := by
  rw [decode, decode, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk' := mem_range.mp hk
  apply (readLag_error N k _ (fun s => h s k hk')).trans
  apply (mul_le_mul_of_nonneg_right (grid_mass hk' _ (folded_le hf))
    (by positivity : 0 ≤ (N:ℝ)*(q/2))).trans_eq
  ring

/-- Nearest-grid rounding, with the fixed tie convention. -/
private lemma round_one (hq : 0 < q) (x : ℝ) :
    |q * (rnd (x/q) : ℝ) - x| ≤ q/2 := by
  have he : |(rnd (x/q) : ℝ) - x/q| ≤ 1/2 := by
    rw [rnd, abs_le]
    constructor <;> linarith only [Int.floor_le (x/q+1/2), Int.lt_floor_add_one (x/q+1/2)]
  calc
    _ = q * |(rnd (x/q) : ℝ) - x/q| := by
      rw [← abs_of_pos hq, ← abs_mul, mul_sub, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hq.le).trans_eq (by ring)

/-- Deterministic rule for the integer codes from all lags. -/
def rule (N : ℕ) (q : ℝ) (f : ℕ → ℕ → ℝ) (c : Codes) : ℝ :=
  decode N f (fun s k => q*(c s k:ℝ))

theorem rule_error (hq : 0 < q) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) (a : Signal) :
    |rule N q f (record N q a) - quadratic N f a| ≤
      (N:ℝ)*q*B * ∑ k ∈ range N, ((2*N).choose (order N k):ℝ) * 2^(order N k) := by
  rw [rule, ← decode_exact]
  exact decode_error hq.le hf (fun s k _ => round_one hq (data N a s k))

end TriangleMoments.LagInterpolation
end
