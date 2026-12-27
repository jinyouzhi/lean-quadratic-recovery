import TriangleMoments.High.CoreDef
import TriangleMoments.High.PadBasis
import TriangleMoments.High.LinearGrid

/-!
The rightmost r factors are independent of t. Removing them preserves
coefficientwise monotonicity before the middle, including the original
factorial normalization. Pairing them with the extra zeros at -1 costs
at most a factor (16/15)^r in coefficient mass.
-/

noncomputable section
namespace TriangleMoments.LagInterpolation.Step
open Polynomial Finset CutKernel

variable {N k r t : ℕ}

theorem core_factor (h : t+r ≤ order N k) :
    oriented N k t = core N k r t * sharedEnd N k r := by
  let d := order N k-t-r
  have hd : d+r = order N k-t := by unfold d; omega
  have hs (j : ℕ) : t+(d+j+1) = order N k-r+(j+1) := by unfold d; omega
  have he := prod_range_add (fun j => factor N k (t+(j+1))) d r
  rw [hd] at he
  simp only [hs] at he
  rw [oriented, right, he, core, sharedEnd]
  unfold d
  simp only [mul_assoc]

theorem core_alt (N k r t : ℕ) : Alt (core N k r t) :=
  (alt_left N k t).mul ((alt_denom (order N k-t)).mul
    (Alt.prod _ _ fun _ => alt_factor _ _ _))

theorem shared_alt (N k r : ℕ) : Alt (sharedEnd N k r) :=
  Alt.prod _ _ fun _ => alt_factor _ _ _

private lemma tail_step {m r : ℕ} (hr : r ≤ m) (N k t : ℕ) :
    denom (m+1) * (∏ j ∈ range (m+1-r), factor N k (t+(j+1))) =
      (denom m * (∏ j ∈ range (m-r), factor N k (t+1+(j+1)))) *
        (C ((m:ℝ)+1)⁻¹ * factor N k (t+1)) := by
  rw [denom, prod_range_succ, show m+1-r = m-r+1 by omega, prod_range_succ', denom]
  simp only [show ∀ j : ℕ, t+(j+1+1) = t+1+(j+1) by intro; omega]
  ring

theorem core_gap (h : 2*(t+2) ≤ N-k) (hr : t+1+r ≤ order N k) :
    Alt (core N k r (t+1) - core N k r t) := by
  let m := order N k-(t+1)
  have hm : t < m := by unfold m order; omega
  have hmr : r ≤ m := by unfold m; omega
  have he : order N k-t = m+1 := by unfold m; omega
  rw [core, core, he, left_next, tail_step hmr]
  have hprod : Alt (denom m * (∏ j ∈ range (m-r), factor N k (t+1+(j+1)))) :=
    (alt_denom m).mul (Alt.prod _ _ fun _ => alt_factor _ _ _)
  have hgap := ((alt_left N k t).mul hprod).mul (factor_gap hm N k)
  convert hgap using 1
  unfold m
  ring

/-- No cancellation occurs in an alternating polynomial evaluated at -1. -/
theorem Alt.mass_eq {p : ℝ[X]} (hp : Alt p) : mass p = p.eval (-1) := by
  rw [mass, eval_eq_sum, Polynomial.sum_def]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = |(-1:ℝ)^i * p.coeff i| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ = _ := by rw [abs_of_nonneg (hp i), mul_comm]


theorem core_mass_mul (ht : t+r ≤ order N k) :
    mass (core N k r t) * mass (sharedEnd N k r) = mass (basis N k t) := by
  apply le_antisymm
  · have hx := mass_eval (basis N k t) (by norm_num : |(-1:ℝ)| ≤ 1)
    rw [basis_eq, core_factor ht, eval_mul, eval_C, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, eval_mul, ← (core_alt _ _ _ _).mass_eq,
      ← (shared_alt _ _ _).mass_eq, abs_of_nonneg (mul_nonneg (mass_nonneg _) (mass_nonneg _))] at hx
    simpa only [basis_eq, core_factor ht] using hx
  · rw [basis_eq, core_factor ht]
    apply (mass_C_mul _ _).trans
    rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mass_mul _ _

private lemma tail_prod_mass (r : ℕ) (p : ℕ → ℝ[X]) :
    mass (∏ j ∈ range r, p j) ≤ ∏ j ∈ range r, mass (p j) := by
  induction r with
  | zero => simp [mass_one]
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _))

private lemma tail_pair (hN : 16 ≤ N) (hr : 16*r ≤ N) (hk : k < r)
    (j : ℕ) (hj : j < r) :
    mass (factor N k (order N k-r+(j+1)) * (1+X)) ≤
      (16/15:ℝ) * (factor N k (order N k-r+(j+1))).eval (-1) := by
  let i := order N k-r+(j+1)
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 7*(N:ℝ) ≤ 8*i := by
    exact_mod_cast (show 7*N ≤ 8*i by unfold i order; omega)
  have hu : 2*(i:ℝ)+k+2 ≤ 2*N := by
    exact_mod_cast (show 2*i+k+2 ≤ 2*N by unfold i order; omega)
  have hy : 0 ≤ offset k + i := by unfold offset; positivity
  have hyn : offset k + i ≤ N := by unfold offset; linarith only [hu]
  unfold factor
  apply (paired_mass hy hyn).trans
  rw [eval_sub, eval_mul, eval_C, eval_C, eval_X]
  unfold offset
  change 2*(N:ℝ) ≤ 16/15 * (1+(k:ℝ)/2 + i - N*(-1))
  linarith only [hl, hn, Nat.cast_nonneg (α:=ℝ) k]

theorem shared_mass (hN : 16 ≤ N) (hr : 16*r ≤ N) (hk : k < r) :
    mass (sharedEnd N k r * (1+X)^r) ≤ (16/15:ℝ)^r * mass (sharedEnd N k r) := by
  let f (j : ℕ) := factor N k (order N k-r+(j+1))
  have he : sharedEnd N k r * (1+X)^r = ∏ j ∈ range r, f j * (1+X) := by
    rw [prod_mul_distrib, prod_const, card_range]
    rfl
  rw [he, (shared_alt _ _ _).mass_eq]
  apply (tail_prod_mass r (fun j => f j * (1+X))).trans
  have hb : (∏ j ∈ range r, mass (f j * (1+X))) ≤
      ∏ j ∈ range r, (16/15:ℝ) * (f j).eval (-1) :=
    prod_le_prod₀ (fun _ _ => mass_nonneg _) fun j hj => tail_pair hN hr hk j (mem_range.mp hj)
  rw [prod_mul_distrib, prod_const, card_range, ← eval_prod] at hb
  exact hb

theorem shared_gain (hN : 16 ≤ N) (hr : 16*r ≤ N) (hk : k < r)
    (ht : t+r ≤ order N k) :
    mass (core N k r t) * mass (sharedEnd N k r * (1+X)^r) ≤
      (16/15:ℝ)^r * mass (basis N k t) := by
  rw [← core_mass_mul ht, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shared_mass hN hr hk) (mass_nonneg _)

end TriangleMoments.LagInterpolation.Step
end
