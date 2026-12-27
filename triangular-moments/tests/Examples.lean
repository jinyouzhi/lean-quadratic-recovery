import TriangleMoments

/-! Small consumers of the independent interfaces. -/
open TriangleMoments Moments FixedGrid

-- The common scale is shared across a countably infinite array.
example (X Y : ℕ × ℕ → ℝ)
    (hs : Summable (fun i => |X i - Y i|)) (hd : (∑' i, |X i - Y i|) < 1/4096) :
    ∃ t ∈ Set.Icc (1/2:ℝ) 1, ∀ i,
      rnd (t * X i / (1/1024)) = rnd (t * Y i / (1/1024)) :=
  exists_common (by norm_num) hs (by linarith)

-- Read the exact triangular statistic from orders zero and one.
example {a c : Signal} {N : ℕ}
    (h0 : ∀ k < N, data N a 0 k = data N c 0 k)
    (h1 : ∀ k < N, data N a 1 k = data N c 1 k) :
    triangular N a = triangular N c := by
  apply exact_statistic
  intro s hs
  interval_cases s
  · exact h0
  · exact h1

-- A general cut with an arbitrary location, not tied to t = N.
example {N t : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq : 0 < q) :
    ∃ E : Codes → ℝ, ∀ a : Signal,
      |E (record N q a) - Interpolation.statistic N (fun j => if j ≤ t then 1 else 0) a| ≤
        (N:ℝ)^2*q*(1*2^(6*N)) := by
  apply Interpolation.estimator hN hq
  intro j _
  split <;> norm_num

-- The positive part of the constant-precision range includes the zero-bit grid.
example : ∀ᶠ N : ℕ in Filter.atTop, Fine.rate N 0 / 2^46 ≤ Risk.risk N 0 := by
  filter_upwards [Risk.sharp_rate] with N h
  exact (h 0 (by simp)).1

-- A linear rule on the basic triangle. No signal hypothesis is required.
example {N : ℕ} (a : Signal) {q : ℝ} (hq : 0 < q) :
    |LagInterpolation.linearRule N q (LagInterpolation.cutFilters N) (record N q a) -
      triangular N a| ≤ q*8^N :=
  LagInterpolation.cut_rule hq a

-- A user can trade a specified number of additional orders for a smaller bound.
example {N : ℕ} (hN : 8 ≤ N) (b : ℕ) :
    Risk.risk N b ≤ 3*N*(1/2:ℝ)^b*8^N*(4/5:ℝ)^(N/8) :=
  Risk.pad_upper hN (by omega) b

-- Even a nonzero intercept on the original triangle is covered.
open LagInterpolation in
example {N b : ℕ} (hN : 2048 ≤ N) (hb : (N+1)*(Nat.log 2 N+3) ≤ b)
    {P : Filters} (hp : finiteOrders N P) (c : ℝ) :
    ∃ a : Signal, Model.Admissible N a ∧ ∀ z : Signal,
      let q := (1/2:ℝ)^b
      |linearRule N q (padFilters N (logPad N)) (record N q z) - triangular N z| <
      |linearRule N q P (record N q a) + c - triangular N a| :=
  by simpa only [one_mul, logPad] using (explicit_enlargement hN hb).2.2.2 P hp c

-- A concrete finite-width comparison. The width is 80 at N = 2048.
example : LagInterpolation.gainOn 2048 80 ((1/2)^28686) 1 :=
  LagInterpolation.explicit_enlargement (b:=28686) le_rfl (by decide)

-- A fixed gain can be chosen before N. The same grid supports every bias.
example : ∃ r : ℕ, ∀ {N : ℕ} {q : ℝ}, 32 ≤ N → 16*r ≤ N → 0 < q →
    8*N*q*(2*(N:ℝ))^N ≤ 1 → LagInterpolation.gainOn N r q 2 :=
  LagInterpolation.fixed_enlargement 2 (by norm_num)

-- Exploit the exact grid condition at a power of two.
set_option maxRecDepth 4096 in
open TriangleMoments.LagInterpolation in
example {b : ℕ} (hb : 24590 ≤ b) : gainByReplacement 2048 72 ((1/2)^b) 1 := by
  have hs : 8*(2048:ℝ)*(1/2:ℝ)^b*(2*(2048:ℝ))^2048 ≤ 1 := by
    rw [one_div,inv_pow,show 8*(2048:ℝ)=2^14 by norm_num,
      show 2*(2048:ℝ)=2^12 by norm_num, ← pow_mul, mul_right_comm, ← pow_add,
      ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  apply replace_of_bound (by decide) (by decide) (by positivity) one_pos
    (fun _ hp c _ h => disk_affine_lower (by decide) (by positivity) hs hp c h)
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num1

-- A concrete competing affine rule may have any intercept or weights.
open LagInterpolation in
example (P : Filters) (hp : finiteOrders 32 P) (c : ℝ) :
    ∃ a : Signal, Model.Admissible 32 a ∧ ∀ z : Signal,
      let q := (1/2:ℝ)^200
      256*|Design32.rule q (record 32 q z) - triangular 32 z| <
        |linearRule 32 q P (record 32 q a) + c - triangular 32 a| :=
  Design32.strict_gain le_rfl P hp c

-- The compression theorem does not require distinct or evenly spaced nodes.
example (x : Fin 7 → ℝ) (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, q.support ⊆ p.support ∧ q.support.card ≤ 7 ∧
      CutKernel.mass q ≤ CutKernel.mass p ∧ ∀ i, q.eval (x i) = p.eval (x i) := by
  simpa only [Fintype.card_fin] using Sparse.compress x p
