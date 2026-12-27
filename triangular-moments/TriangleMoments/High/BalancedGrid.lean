import TriangleMoments.High.BalancedRead

/-! An exactly represented scale turns adjacent balanced probes into
a single polynomial with an approximate Kronecker-delta response. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N i j s : ℕ} {P : Filters} {ρ : ℝ}

/-- At this integral scale every queried moment of a two-point probe
is an integer in units of the grid, including negative entries. -/
def largeScale (N : ℕ) := (2*N)^N

theorem large_cast (N : ℕ) : (largeScale N:ℝ) = (2*(N:ℝ))^N := by
  simp [largeScale]

private lemma midpoint_int (hN : 0 < N) (hs : s < N) (x : ℕ) :
    ∃ z : ℤ, (largeScale N:ℝ)*((x:ℝ)/(2*N))^s = z := by
  refine ⟨((2*N:ℤ)^(N-s) * x^s),?_⟩
  rw [large_cast,div_pow]
  push_cast
  rw [show (2*(N:ℝ))^N = (2*(N:ℝ))^(N-s) * (2*(N:ℝ))^s by
    rw [← pow_add,Nat.sub_add_cancel hs.le]]
  field_simp

private lemma node_int (hN : 0 < N) (hs : s < N) (i : ℕ) :
    ∃ z : ℤ, (largeScale N:ℝ)*((i:ℝ)/N)^s = z := by
  obtain ⟨z,hz⟩ := midpoint_int hN hs (2*i)
  refine ⟨z,?_⟩
  rw [show (i:ℝ)/N = ((2*i:ℕ):ℝ)/(2*N) by push_cast; field_simp]
  exact hz

private lemma no_round (g : ℕ → ℝ) (s : ℕ) (n : ℕ)
    (h : ∃ z : ℤ, (n:ℝ)*g s = z) : digits n g s = n*g s := by
  obtain ⟨z,hz⟩ := h
  rw [digits,hz,rnd_integer]

theorem exact_response (hN : 0 < N) (hp : finiteOrders N P)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N) :
    response N P i j (largeScale N) =
      (largeScale N:ℝ) * ((P 0).eval ((i:ℝ)/N) + (P 0).eval ((j:ℝ)/N)
        - (P (j-i)).eval (((i:ℝ)+j)/(2*N))) := by
  have a : applyRow (P 0) (digits (largeScale N) (group0 N i j)) =
      (largeScale N:ℝ) * ((P 0).eval ((i:ℝ)/N) + (P 0).eval ((j:ℝ)/N)) := by
    rw [← applyRow_eval,← applyRow_eval,applyRow,applyRow,applyRow,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro s hs
    have hh : s < N := by simpa using hp.low hN hs
    obtain ⟨x,hx⟩ := node_int hN hh i
    obtain ⟨y,hy⟩ := node_int hN hh j
    rw [no_round _ _ _ (by
      refine ⟨x+y,?_⟩
      rw [group0,mul_add,hx,hy,Int.cast_add])]
    unfold group0
    ring
  have b : applyRow (P (j-i)) (digits (largeScale N) (group1 N i j)) =
      -((largeScale N:ℝ) * (P (j-i)).eval (((i:ℝ)+j)/(2*N))) := by
    rw [← applyRow_eval,applyRow,applyRow,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    have hl := hp.low (by omega : j-i < N) hs
    obtain ⟨x,hx⟩ := midpoint_int hN (by omega : s < N) (i+j)
    rw [no_round _ _ _ (by
      refine ⟨-x,?_⟩
      rw [group1,mul_neg,Int.cast_neg,←Nat.cast_add,hx])]
    unfold group1
    ring
  rw [response,a,b]
  ring

def polarity (N : ℕ) : ℝ := if Even N then 1 else -1

def adjacentPoly (N : ℕ) (P : Filters) : ℝ[X] :=
  C (polarity N) *
    ((P 0).comp (C (N:ℝ)⁻¹ * X) + (P 0).comp (C (N:ℝ)⁻¹ * (X+1)) -
      (P 1).comp (C (2*(N:ℝ))⁻¹ * (C 2*X+1)))

theorem adjacent_eval (N : ℕ) (P : Filters) (x : ℝ) :
    (adjacentPoly N P).eval x =
      polarity N * ((P 0).eval (x/N) + (P 0).eval ((x+1)/N) -
        (P 1).eval ((2*x+1)/(2*N))) := by
  simp only [adjacentPoly,eval_mul,eval_C,eval_sub,eval_add,eval_comp,eval_X,eval_one]
  simp only [div_eq_inv_mul]

theorem adjacent_degree (hN : 2 ≤ N) (hp : finiteOrders N P) :
    (adjacentPoly N P).natDegree < N := by
  have hd (p : ℝ[X]) (x : ℝ) (h : p.natDegree < N) (u : ℝ[X])
      (hu : u.natDegree ≤ 1) : (p.comp (C x*u)).natDegree < N := by
    rw [natDegree_comp]
    have hm := Nat.mul_le_mul_left p.natDegree ((natDegree_C_mul_le x u).trans hu)
    rw [Nat.mul_one] at hm
    exact hm.trans_lt h
  have h0 : (P 0).natDegree < N := by simpa using hp 0 (by omega)
  have h1 := lt_of_lt_of_le (hp 1 (by omega)) (Nat.sub_le N 1)
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (hd _ _ h0 _ (by simp)) (hd _ _ h0 _
      ((natDegree_add_le _ _).trans (by simp)))
  · exact hd _ _ h1 _ ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)))

theorem adjacent_near (hN : 3 ≤ N) (hp : finiteOrders N P)
    (hb : probeBounds N P ρ) (i : ℕ) (hi : i ∈ Icc 1 (N-1)) :
    |(adjacentPoly N P).eval (i:ℝ) - (if i=N/2 then 1 else 0)| ≤ ρ / (2*(N:ℝ))^N := by
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hl := hb i (i+1) hi (by omega) (by omega) (largeScale N)
    (by rw [large_cast]; linarith [show 0 ≤ (2*(N:ℝ))^N by positivity])
  rw [exact_response (by omega) hp hi (by omega) (by omega),targetPair,
      pair_adjacent hN hi (by omega),one_pow,one_mul,← mul_sub,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),large_cast,show i+1-i=1 by omega,
      Nat.cast_add,Nat.cast_one,show (i:ℝ)+(i+1) = 2*i+1 by ring] at hl
  rw [adjacent_eval,polarity,le_div_iff₀' (by positivity)]
  by_cases he : Even N
  · simpa only [ite_eq_left he,one_mul] using hl
  · simp only [ite_eq_right he,neg_one_mul,sub_neg_eq_add] at *
    rw [show ∀ a b : ℝ, -a-b = -(a+b) from fun _ _ => by ring,abs_neg]
    exact hl

end TriangleMoments.LagInterpolation
end
