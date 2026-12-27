import TriangleMoments.High.LagCost

/-! Two-sided estimates for the binomial products in the central lag rule. -/
noncomputable section
namespace TriangleMoments.LagInterpolation

/-- A square lower bound valid also at zero. The recurrence leaves
a constant slack of four in the polynomial comparison. -/
theorem central_square_lower (N : ℕ) :
    ((4:ℝ)^N)^2 ≤ (4*(N:ℝ)+1)*(N.centralBinom:ℝ)^2 := by
  induction N with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have he : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hp : 16*((n:ℝ)+1)^2*(4*(n:ℝ)+1) ≤
        (4*((n:ℝ)+1)+1)*(2*(2*(n:ℝ)+1))^2 := by
      linarith only
    rw [Nat.cast_succ, pow_succ (4:ℝ)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mp
    calc
      _ = 16*((n:ℝ)+1)^2*((4:ℝ)^n)^2 := by ring
      _ ≤ 16*((n:ℝ)+1)^2*((4*(n:ℝ)+1)*(n.centralBinom:ℝ)^2) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (4*((n:ℝ)+1)+1)*(2*(2*(n:ℝ)+1))^2*(n.centralBinom:ℝ)^2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = (4*((n:ℝ)+1)+1)*(((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2 := by
        rw [he]
        ring
      _ = _ := by ring

private lemma scaled_lower {n N : ℕ} {x : ℝ} (hn : n < N) (hx : (n.centralBinom:ℝ) ≤ x) :
    ((4:ℝ)^n)^2 ≤ 4*(N:ℝ)*x^2 := by
  apply (central_square_lower n).trans
  have h : 4*(n:ℝ)+1 ≤ 4*(N:ℝ) := by
    exact_mod_cast (show 4*n+1 ≤ 4*N by omega)
  exact mul_le_mul h (pow_le_pow_left₀ (by positivity) hx 2) (sq_nonneg _) (by positivity)

private lemma scaled_upper {n N : ℕ} {x : ℝ} (hn : N ≤ 3*n+1) (hx : 0 ≤ x)
    (hx' : x ≤ (n.centralBinom:ℝ)) :
    (N:ℝ)*x^2 ≤ ((4:ℝ)^n)^2 := by
  apply le_trans _ (central_square n)
  have h : (N:ℝ) ≤ 3*(n:ℝ)+1 := by exact_mod_cast hn
  exact mul_le_mul h (pow_le_pow_left₀ hx hx' 2) (sq_nonneg _) (by positivity)

theorem central_choose_le {n N : ℕ} (hnN : n ≤ N) (_hn : 1 ≤ n) :
    ((n-1).choose (n/2-1):ℝ) ≤ ((N-1).choose ((N-1)/2):ℝ) := by
  exact_mod_cast (Nat.choose_le_choose (n/2-1) (Nat.sub_le_sub_right hnN 1)).trans
    (Nat.choose_le_middle _ _)

theorem central_product_lower {N : ℕ} (hN : 3 ≤ N) :
    (8:ℝ)^N ≤ 128*(N:ℝ)*((N-2).choose (N/2-1):ℝ)*((2*N-1).choose (N-1):ℝ) := by
  let a := N/2-1
  let b := N-1
  let x := ((N-2).choose (N/2-1):ℝ)
  let y := ((2*N-1).choose (N-1):ℝ)
  have hx : (a.centralBinom:ℝ) ≤ x := by
    unfold x a Nat.centralBinom
    exact_mod_cast Nat.choose_le_choose (N/2-1) (show 2*(N/2-1) ≤ N-2 by omega)
  have hy : (b.centralBinom:ℝ) ≤ y := by
    unfold y b Nat.centralBinom
    exact_mod_cast Nat.choose_le_choose (N-1) (show 2*(N-1) ≤ 2*N-1 by omega)
  have hx' := scaled_lower (show a < N by unfold a; omega) hx
  have hy' := scaled_lower (show b < N by unfold b; omega) hy
  have hp : (4:ℝ)^a * 4^b ≤ 4*(N:ℝ)*x*y := by
    have hx₀ : 0 ≤ x := by unfold x; positivity
    have hy₀ : 0 ≤ y := by unfold y; positivity
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]
    exact (mul_le_mul hx' hy' (sq_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    (8:ℝ)^N ≤ 32*((4:ℝ)^a * 4^b) := by
      rw [show (8:ℝ) = 2^3 by norm_num,show (32:ℝ) = 2^5 by norm_num,
        show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold a b
      omega
    _ ≤ 32*(4*(N:ℝ)*x*y) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by unfold x y; ring

theorem central_product_upper_one (N : ℕ) :
    ((2*N).choose N:ℝ) * ((N-1).choose ((N-1)/2):ℝ) * N ≤ (8:ℝ)^N := by
  let x := ((2*N).choose N:ℝ)
  let y := ((N-1).choose ((N-1)/2):ℝ)
  have hx : x ≤ (N.centralBinom:ℝ) := le_rfl
  have hy : y ≤ ((N/2).centralBinom:ℝ) := by
    unfold y
    exact_mod_cast (Nat.choose_le_choose ((N-1)/2)
      (show N-1 ≤ 2*(N/2) by omega)).trans (Nat.choose_le_centralBinom _ _)
  have hx' := scaled_upper (show N ≤ 3*N+1 by omega) (by unfold x; positivity) hx
  have hy' := scaled_upper (show N ≤ 3*(N/2)+1 by omega) (by unfold y; positivity) hy
  calc
    x*y*N ≤ (4:ℝ)^N * 4^(N/2) := by
      have hx₀ : 0 ≤ x := by unfold x; positivity
      have hy₀ : 0 ≤ y := by unfold y; positivity
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow ((4:ℝ)^N)]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul hx' hy' (by positivity) (sq_nonneg _))
    _ ≤ (8:ℝ)^N := by
      rw [show (8:ℝ) = 2^3 by norm_num,show (4:ℝ) = 2^2 by norm_num,
        ← pow_mul,← pow_mul,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem central_product_upper {N : ℕ} (_hN : 3 ≤ N) :
    ((2*N).choose N:ℝ) * ((N-1).choose ((N-1)/2):ℝ) * N ≤ 2*(8:ℝ)^N :=
  (central_product_upper_one N).trans (by linarith [show 0 < (8:ℝ)^N by positivity])

end TriangleMoments.LagInterpolation
end
