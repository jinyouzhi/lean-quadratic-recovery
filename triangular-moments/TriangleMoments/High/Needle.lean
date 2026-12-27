import TriangleMoments.High.StepBasis

/-!
When one degree of freedom remains after prescribing a Kronecker delta on
a uniform grid, the polynomial is its cardinal polynomial times an affine
factor. Two adjacent observations to the left control that factor.
-/

noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

private lemma cardinal_abs {n t : ℕ} (ht : t ≤ n) (x : ℕ) :
    (n.choose t:ℝ) * (x+n).choose n ≤ |(cardinalStep n t).eval (-(x:ℝ))| := by
  have h := (cardinalStep_negative ht x).trans (le_abs_self _)
  rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h

/-- On nodes 1,...,n+1, every degree ≤ n+1 polynomial interpolating a
unit spike at t+1 has a single free affine factor. -/
theorem needle_factor {n t : ℕ} (ht : t ≤ n) (p : ℝ[X]) (hp : p.natDegree < n+2)
    (he : ∀ i ∈ Icc 1 (n+1), p.eval (i:ℝ) = if i = t+1 then 1 else 0) :
    ∃ a : ℝ, ∀ x : ℝ, p.eval x =
      (cardinalStep n t).eval x * (1 + a * (x - ((t:ℝ)+1))) := by
  let q := cardinalStep n t
  have hq : q.eval 0 ≠ 0 := by
    have h : (n.choose t:ℝ) ≤ |q.eval 0| := by simpa [q] using cardinal_abs ht 0
    exact abs_pos.mp (lt_of_lt_of_le (by exact_mod_cast Nat.choose_pos ht) h)
  let a : ℝ := (1 - p.eval 0 / q.eval 0) / ((t:ℝ)+1)
  let L : ℝ[X] := 1 + C a * (X - C ((t:ℝ)+1))
  have hL (x : ℝ) : L.eval x = 1 + a * (x - ((t:ℝ)+1)) := by
    simp only [L, eval_add, eval_one, eval_mul, eval_C, eval_sub, eval_X]
  have hd : L.natDegree ≤ 1 := by
    unfold L
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C _))
  have hpq : p = q * L := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f:=fun i : Fin (n+2) => (i.val:ℝ))
    · intro i j hij
      apply Fin.ext
      change (i.val:ℝ) = j.val at hij
      exact_mod_cast hij
    · intro i
      rw [eval_mul, hL]
      cases h : i.val with
      | zero =>
        rw [Nat.cast_zero]
        unfold a
        field_simp
        ring
      | succ j =>
        have hi := i.isLt
        have hj : j ≤ n := by omega
        unfold q
        rw [he (j+1) (mem_Icc.mpr (by omega)), Nat.cast_succ, cardinalStep_eval hj t]
        by_cases hjt : j = t
        · simp [hjt]
        · simp [hjt]
    · rw [Fintype.card_fin]
      exact max_lt hp (Nat.lt_succ_of_le
        (natDegree_mul_le.trans (Nat.add_le_add (cardinalStep_degree ht) hd)))
  exact ⟨a, fun x => by rw [hpq, eval_mul, hL]⟩


/-- A pair of adjacent evaluations controls the spike, even when a degree of
freedom is left. The point at 0 is included when n = 0. -/
theorem needle_pair {n t : ℕ} (ht : t ≤ n) (p : ℝ[X]) (hp : p.natDegree < n+2)
    (he : ∀ i ∈ Icc 1 (n+1), p.eval (i:ℝ) = if i = t+1 then 1 else 0) :
    (n.choose t:ℝ) * (n+n).choose n ≤ ((t:ℝ)+n+2) *
      (|p.eval (-((n:ℝ)+1))| + |p.eval (-(n:ℝ))|) := by
  obtain ⟨a,ha⟩ := needle_factor ht p hp he
  let S : ℝ := (n.choose t:ℝ) * (n+n).choose n
  let L (x : ℝ) := 1 + a * (x - ((t:ℝ)+1))
  let x : ℝ := -((n:ℝ)+1)
  let y : ℝ := -(n:ℝ)
  let D : ℝ := (t:ℝ)+n+2
  have hS : 0 ≤ S := by unfold S; positivity
  have hD : 0 ≤ D-1 := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) t, Nat.cast_nonneg (α:=ℝ) n]
  have hD' : 0 ≤ D := by linarith
  have hL : 1 ≤ D * (|L x| + |L y|) := by
    calc
      (1:ℝ) = |D * L y - (D-1) * L x| := by
        rw [show D * L y - (D-1) * L x = 1 by unfold L x y D; ring, abs_one]
      _ ≤ |D * L y| + |(D-1) * L x| := abs_sub _ _
      _ ≤ D * (|L x| + |L y|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hD']
        nlinarith [abs_nonneg (L x)]
  have hX : S ≤ |(cardinalStep n t).eval x| := by
    calc
      S ≤ (n.choose t:ℝ) * (n+1+n).choose n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show n+1+n = (n+n).succ by omega]
        exact_mod_cast Nat.choose_le_succ (n+n) n
      _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one, x] using cardinal_abs ht (n+1)
  have hY : S ≤ |(cardinalStep n t).eval y| := cardinal_abs ht n
  calc
    S = S * 1 := (mul_one _).symm
    _ ≤ S * (D * (|L x| + |L y|)) := mul_le_mul_of_nonneg_left hL hS
    _ = D * (S * |L x| + S * |L y|) := by ring
    _ ≤ D * (|p.eval x| + |p.eval y|) := by
      rw [ha x, ha y, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hX (abs_nonneg (L x)))
        (mul_le_mul_of_nonneg_right hY (abs_nonneg (L y)))) hD'

private lemma central_step (r m : ℕ) :
    (m+1).choose r ≤ 2 * m.choose (m/2) := by
  cases r with
  | zero =>
    rw [Nat.choose_zero_right]
    have hh : 0 < m.choose (m/2) := Nat.choose_pos (by omega)
    omega
  | succ r =>
    rw [Nat.choose_succ_succ, two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle r m) (Nat.choose_le_middle (r+1) m)

private lemma three_rows (n : ℕ) :
    (n+n+3).choose (n+1) ≤ 8 * (n+n).choose n := by
  have h1 := central_step (n+1) (n+n+2)
  have h2 := central_step ((n+n+2)/2) (n+n+1)
  have h3 := central_step ((n+n+1)/2) (n+n)
  rw [show (n+n)/2 = n by omega] at h3
  exact h1.trans ((Nat.mul_le_mul_left 2 (h2.trans (Nat.mul_le_mul_left 2 h3))).trans_eq (by ring))


/-- For the central spike, the two extrapolation points lose at most
a factor 12N relative to the step's binomial lower bound. -/
theorem needle_lower_twelve {N : ℕ} (hN : 2 ≤ N) (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Icc 1 (N-1), p.eval (i:ℝ) = if i=N/2 then 1 else 0) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      (12*(N:ℝ)) * (|p.eval (-(N:ℝ)+1)| + |p.eval (-(N:ℝ)+2)|) := by
  let n := N-2
  let t := N/2-1
  have hn : n+2 = N := by unfold n; omega
  have ht : t ≤ n := by unfold t n; omega
  have hh : ∀ i ∈ Icc 1 (n+1), p.eval (i:ℝ) = if i=t+1 then 1 else 0 := by
    rw [show n+1 = N-1 by omega, show t+1 = N/2 by unfold t; omega]
    exact he
  have hp' := needle_pair ht p (by omega) hh
  have hc : ((2*N-1).choose (N-1):ℝ) ≤ 8 * ((n+n).choose n:ℝ) := by
    rw [show 2*N-1 = n+n+3 by omega, show N-1 = n+1 by omega]
    exact_mod_cast three_rows n
  have hnr : (n:ℝ)+2=N := by exact_mod_cast hn
  rw [show -((n:ℝ)+1) = -(N:ℝ)+1 by linarith, show -(n:ℝ) = -(N:ℝ)+2 by linarith] at hp'
  have htn : 8*((t:ℝ)+n+2) ≤ 12*(N:ℝ) := by
    exact_mod_cast (show 8*(t+n+2) ≤ 12*N by unfold t; omega)
  calc
    (n.choose t:ℝ) * ((2*N-1).choose (N-1):ℝ) ≤ (n.choose t:ℝ) * (8 * ((n+n).choose n:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 8 * ((n.choose t:ℝ) * ((n+n).choose n:ℝ)) := by ring
    _ ≤ 8 * (((t:ℝ)+n+2) * (|p.eval (-(N:ℝ)+1)| + |p.eval (-(N:ℝ)+2)|)) :=
      mul_le_mul_of_nonneg_left hp' (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htn (by positivity)

theorem needle_lower {N : ℕ} (hN : 32 ≤ N) (p : Polynomial ℝ) (hp : p.natDegree < N)
    (he : ∀ i ∈ Icc 1 (N-1), p.eval (i:ℝ) = if i=N/2 then 1 else 0) :
    ((N-2).choose (N/2-1):ℝ) * ((2*N-1).choose (N-1):ℝ) ≤
      (128*(N:ℝ)) * (|p.eval (-(N:ℝ)+1)| + |p.eval (-(N:ℝ)+2)|) := by
  apply (needle_lower_twelve (by omega) p hp he).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (by positivity)

end TriangleMoments.LagInterpolation
end
