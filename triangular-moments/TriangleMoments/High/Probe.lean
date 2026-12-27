import TriangleMoments.High.LimitScale

/-! Exact moment readings and triangular sums for balanced two-point signals. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments

variable {N i j : ℕ}

/-- Two opposite pulses, at indices `i` and `j`. -/
def pair (i j : ℕ) (u : ℝ) : Signal :=
  fun x => if x = i then u else if x = j then -u else 0

private lemma pair_reduce (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (u : ℝ) (f : ℕ → ℝ) (hf : ∀ x, pair i j u x = 0 → f x = 0) :
    (∑ x ∈ Icc 1 N, f x) = f i + f j := by
  have hs : ({i, j} : Finset ℕ) ⊆ Icc 1 N := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    omega
  rw [← sum_pair hij.ne]
  symm
  apply sum_subset hs
  intro x _ hx
  apply hf
  simp only [mem_insert, mem_singleton, not_or] at hx
  simp [pair, hx.1, hx.2]

private lemma pair_sum (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (u : ℝ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 N, pair i j u x * f x) = u * (f i - f j) := by
  rw [pair_reduce hi hij hj u _ (fun x hx => by rw [hx, zero_mul])]
  simp [pair, hij.ne', sub_eq_add_neg, mul_add]

theorem pair_ok {u : ℝ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (hN : 3 ≤ N) (hu : |u| ≤ 1/2) : Model.Admissible N (pair i j u) := by
  apply Model.admissible_of_sum_abs_le_one hN
  · rw [pair_reduce hi hij hj u _ (fun _ hx => hx)]
    simp [pair, hij.ne']
  · rw [pair_reduce hi hij hj u _ (fun _ hx => by rw [hx, abs_zero])]
    simp only [pair, ite_true, ite_eq_right hij.ne', abs_neg]
    linarith

/-- Only the zero lag and the separation of the two pulses can contribute. -/
theorem pair_data (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (u : ℝ) (s k : ℕ) :
    data N (pair i j u) s k = u^2 / N *
      (if k = 0 then ((i:ℝ)/N)^s + ((j:ℝ)/N)^s
       else if k = j-i then -(((i:ℝ)+j)/(2*N))^s else 0) := by
  have he : (∑ x ∈ Moments.diag N k, Moments.midpoint N k x ^ s * pair i j u x * pair i j u (x+k)) =
      u * (Moments.midpoint N k i ^ s * pair i j u (i+k) -
        Moments.midpoint N k j ^ s * pair i j u (j+k)) := by
    rw [← pair_sum hi hij hj u (fun x => Moments.midpoint N k x ^ s * pair i j u (x+k))]
    calc
      _ = ∑ x ∈ Moments.diag N k, pair i j u x * (Moments.midpoint N k x ^ s * pair i j u (x+k)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        refine sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le N k)) ?_
        intro x hx ho
        have : N < x+k := by
          simp only [Moments.diag, mem_Icc] at hx ho
          omega
        simp [pair, show x+k ≠ i by omega, show x+k ≠ j by omega]
  rw [data, he]
  by_cases hz : k = 0
  · subst k
    have hd (x : ℕ) : Moments.midpoint N 0 x = (x:ℝ)/N := by
      unfold Moments.midpoint
      push_cast
      ring
    simp only [hd, Nat.add_zero, pair, ite_true, ite_eq_right hij.ne']
    ring
  have hj' : pair i j u (j+k) = 0 := by
    simp [pair, show j+k ≠ i by omega, hz]
  rw [hj', ite_eq_right hz]
  by_cases hk : k = j-i
  · have h : i+k = j := by omega
    have hm : Moments.midpoint N k i = ((i:ℝ)+j)/(2*N) := by
      have hh : (i:ℝ)+k = j := by exact_mod_cast h
      unfold Moments.midpoint
      rw [← hh]
      ring
    rw [h, hm, ite_eq_left hk]
    simp only [pair, ite_eq_right hij.ne', ite_true]
    ring
  · simp [pair, hk, show i+k ≠ j by omega, hz]

theorem pair_tri (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) (u : ℝ) :
    triangular N (pair i j u) = u^2 *
      ((if 2*i ≤ N then 1 else 0) + (if 2*j ≤ N then 1 else 0) -
        2 * (if i+j ≤ N then 1 else 0)) := by
  let F (x y : ℕ) : ℝ := if x+y ≤ N then 1 else 0
  have he (x : ℕ) : (∑ y ∈ Icc 1 (N-x), pair i j u y) = u * (F x i - F x j) := by
    rw [← pair_sum hi hij hj u (F x)]
    have hf : (Icc 1 N).filter (fun y => x+y ≤ N) = Icc 1 (N-x) := by
      ext y
      simp only [mem_filter, mem_Icc]
      omega
    simp only [F, mul_ite, mul_one, mul_zero, ← sum_filter, hf]
  rw [triangular]
  simp_rw [← mul_sum, he]
  rw [pair_sum hi hij hj u (fun x => u * (F x i - F x j))]
  simp only [F, ← two_mul, Nat.add_comm j i]
  ring

/-- An adjacent pair detects the central cut, with a parity-dependent sign. -/
theorem pair_adjacent (hN : 3 ≤ N) (hi : 1 ≤ i) (hj : i < N) (u : ℝ) :
    triangular N (pair i (i+1) u) = u^2 *
      ((if Even N then (1:ℝ) else -1) * (if i=N/2 then (1:ℝ) else 0)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [pair_tri hi (by omega : i < i+1) (show i+1 ≤ 3+n from hj)]
  simp only [Nat.even_iff]
  split_ifs <;> first | omega | ring1

end TriangleMoments.LagInterpolation
