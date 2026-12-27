import TriangleMoments.High.LinearGrid

/-!
Single-coordinate probes for a linear rule. They eliminate the positive
lags and read the zeroth filter polynomial on the diagonal grid. A second
choice of amplitude inserts an exact alternating residue into that row.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N i s k : ℕ} {q A c v R : ℝ} {P : Filters}

/-- A single nonzero entry with squared amplitude A, for A nonnegative. -/
def spike (i : ℕ) (A : ℝ) : Signal := fun j => if j = i then Real.sqrt A else 0

theorem spike_triangular (hi : i ∈ Icc 1 N) (hA : 0 ≤ A) :
    triangular N (spike i A) = A * (if 2*i ≤ N then 1 else 0) := by
  rw [triangular, sum_eq_single_of_mem i hi (fun j _ h => by simp [spike, h])]
  have := mem_Icc.mp hi
  by_cases hm : 2*i ≤ N
  · rw [sum_eq_single_of_mem i (mem_Icc.mpr (by omega)) (fun j _ h => by simp [spike, h]),
      ite_eq_left hm, mul_one]
    simpa only [spike, ite_true, ← sq] using Real.sq_sqrt hA
  · rw [ite_eq_right hm, mul_zero]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_Icc.mp hj
    simp [spike, show j ≠ i by omega]

theorem spike_off (hk : k ≠ 0) (i s N : ℕ) (q A : ℝ) :
    (record N q (spike i A) s k : ℝ) = 0 := by
  have hd : data N (spike i A) s k = 0 := by
    rw [data, sum_eq_zero, zero_div]
    intro j _
    by_cases he : j = i
    · simp [spike, he, hk]
    · simp [spike, he]
  rw [record, hd, zero_div]
  simpa using integer_round 0

theorem spike_diagonal (hi : i ∈ Icc 1 N) (hA : 0 ≤ A) (s : ℕ) :
    data N (spike i A) s 0 = ((i:ℝ)/N)^s * A / N := by
  have hu : i ∈ Moments.diag N 0 := by simpa [Moments.diag] using hi
  have he : Moments.midpoint N 0 i = (i:ℝ)/N := by
    simp only [Moments.midpoint, Nat.cast_zero, add_zero]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  rw [data, sum_eq_single_of_mem i hu (fun j _ h => by simp [spike, h]), he]
  simp only [spike, ite_true, Nat.add_zero, mul_assoc, ← sq, Real.sq_sqrt hA]

/-- The unrounded row is an integer sequence multiplied by c. -/
theorem spike_units (hi : i ∈ Icc 1 N) (hq : 0 < q) (hc : 0 < c) (hs : s < N) :
    data N (spike i (q*(N:ℝ)^N*c)) s 0 / q =
      (N:ℝ)^(N-1-s)*(i:ℝ)^s*c := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [spike_diagonal hi (by positivity), div_pow]
  have he : (N:ℝ)^N = (N:ℝ)^(N-1-s)*(N:ℝ)^s*N := by
    rw [← pow_add, ← pow_succ, show N-1-s+s+1 = N by omega]
  rw [he]
  field_simp

/-- Prescribing the row's rounding residue gives an exact linear response. -/
theorem spike_response (hi : i ∈ Icc 1 N) (hq : 0 < q) (hA : 0 ≤ A)
    (hp : finiteOrders N P)
    (hr : ∀ s < N, (record N q (spike i A) s 0:ℝ) =
      data N (spike i A) s 0 / q - v * (-1:ℝ)^s) :
    linearRule N q P (record N q (spike i A)) - triangular N (spike i A) =
      A * ((P 0).eval ((i:ℝ)/N) - (if 2*i ≤ N then 1 else 0)) -
        (N:ℝ)*q*v * (P 0).eval (-1) := by
  have hi' := mem_Icc.mp hi
  have hn : 0 < N := by omega
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hz (k : ℕ) (_ : k ∈ range N) (hk : k ≠ 0) :
      applyRow (P k) (fun s => record N q (spike i A) s k) = 0 := by
    exact sum_eq_zero fun s _ => by simp only [spike_off hk, mul_zero]
  rw [linearRule, readCode, sum_eq_single_of_mem 0 (mem_range.mpr hn) hz,
      spike_triangular hi hA, mul_sub A, sub_right_comm, ← applyRow_eval, ← applyRow_eval]
  congr 1
  rw [applyRow, applyRow, applyRow, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  have hsn : s < N := by simpa using hp.low hn hs
  rw [hr s hsn, spike_diagonal hi hA]
  field_simp

/-- Error bound tested on a single squared amplitude multiplier c at site i. -/
def spikeTest (N : ℕ) (q : ℝ) (P : Filters) (R : ℝ) (i : ℕ) (c : ℝ) : Prop :=
  |linearRule N q P (record N q (spike i (q*(N:ℝ)^N*c))) -
    triangular N (spike i (q*(N:ℝ)^N*c))| ≤ R

theorem spike_integral (hi : i ∈ Icc 1 N) (hq : 0 < q) (hp : finiteOrders N P)
    (h : spikeTest N q P R i 1) :
    q*(N:ℝ)^N * |(P 0).eval ((i:ℝ)/N) - (if 2*i ≤ N then 1 else 0)| ≤ R := by
  have hr (s : ℕ) (hs : s < N) : (record N q (spike i (q*(N:ℝ)^N*1)) s 0:ℝ) =
      data N (spike i (q*(N:ℝ)^N*1)) s 0 / q - 0 * (-1:ℝ)^s := by
    rw [record, spike_units hi hq zero_lt_one hs, zero_mul, sub_zero, mul_one]
    simpa only [Nat.cast_mul, Nat.cast_pow] using integer_round (N^(N-1-s)*i^s)
  unfold spikeTest at h
  rw [spike_response hi hq (by positivity) hp hr, mul_one, mul_zero, zero_mul, sub_zero,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ q*(N:ℝ)^N)] at h
  exact h

theorem spike_alternating (hN : 4 ≤ N) (hq : 0 < q) (hp : finiteOrders N P)
    (hc : 0 < c) (hc' : c ≤ 2) (hv : 1/6 ≤ v)
    (he : ∀ s < N, (rnd ((N:ℝ)^(N-1-s)*c):ℝ) = (N:ℝ)^(N-1-s)*c - v*(-1:ℝ)^s)
    (h : spikeTest N q P R 1 1) (h' : spikeTest N q P R 1 c) :
    (N:ℝ)*q * |(P 0).eval (-1)| ≤ 18 * R := by
  have hi : 1 ∈ Icc 1 N := mem_Icc.mpr (by omega)
  have hr (s : ℕ) (hs : s < N) : (record N q (spike 1 (q*(N:ℝ)^N*c)) s 0:ℝ) =
      data N (spike 1 (q*(N:ℝ)^N*c)) s 0 / q - v * (-1:ℝ)^s := by
    rw [record, spike_units hi hq hc hs, Nat.cast_one, one_pow, mul_one]
    exact he s hs
  have h₀ := spike_integral hi hq hp h
  unfold spikeTest at h'
  rw [spike_response hi hq (by positivity) hp hr] at h'
  let d := (P 0).eval ((↑(1:ℕ):ℝ)/N) - (if 2*(1:ℕ) ≤ N then 1 else 0)
  let x := (N:ℝ)*q*v * (P 0).eval (-1)
  have hm : |q*(N:ℝ)^N*c*d| ≤ 2*R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q*(N:ℝ)^N*c)]
    calc
      _ = c * (q*(N:ℝ)^N * |d|) := by ring
      _ ≤ 2 * R := mul_le_mul hc' h₀ (by positivity) (by norm_num)
  have hx : |x| ≤ 3*R := by
    calc
      |x| = |q*(N:ℝ)^N*c*d - (q*(N:ℝ)^N*c*d - x)| := by ring_nf
      _ ≤ |q*(N:ℝ)^N*c*d| + |q*(N:ℝ)^N*c*d - x| := abs_sub _ _
      _ ≤ 2*R + R := add_le_add hm h'
      _ = 3*R := by ring
  have hv' : 0 ≤ v := by linarith
  unfold x at hx
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)*q*v)] at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ (N:ℝ)*q*|(P 0).eval (-1)|)]

end TriangleMoments.LagInterpolation
end
