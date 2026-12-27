import TriangleMoments.High.Needle

/-! Evaluating at a nonreal point controls both an affine function
and its slope while losing only the square root of the grid length. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset

/-- A point at distance √N from the real axis in both relevant disks. -/
def diskPoint (N : ℕ) : ℂ := ⟨1-(N:ℝ), Real.sqrt N⟩

theorem disk_room {N : ℕ} (hN : 2 ≤ N) :
    ‖diskPoint N‖ ≤ N ∧ ‖diskPoint N + 1‖ ≤ N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have ha : ∀ z : ℂ, z.re*z.re + z.im*z.im ≤ (N:ℝ)^2 → ‖z‖ ≤ N := by
    intro z hz
    rw [← Complex.normSq_apply, ← Complex.sq_norm] at hz
    exact le_of_sq_le_sq hz (by positivity)
  constructor
  · apply ha
    simp only [diskPoint]
    nlinarith
  · apply ha
    simp only [diskPoint,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    nlinarith

theorem disk_affine {N : ℕ} (hN : 4 ≤ N) (a : ℝ) :
    1 ≤ 2 * Real.sqrt N * ‖1+(a:ℂ)*(diskPoint N-((N/2:ℕ):ℂ))‖ := by
  let z := 1+(a:ℂ)*(diskPoint N-((N/2:ℕ):ℂ))
  let d : ℝ := N-1+((N/2:ℕ):ℝ)
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have hl : (2:ℝ) ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
  have hd : 0 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) (N/2)]
  have hu : 2*d ≤ 3*N := by
    have hm : (2:ℝ)*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    unfold d
    linarith
  have he : Real.sqrt N = Real.sqrt N * z.re + d * z.im := by
    simp only [z,d,diskPoint,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im]
    ring
  apply le_of_mul_le_mul_left _ (by linarith : 0 < Real.sqrt N)
  calc
    _ = Real.sqrt N * z.re + d*z.im := by rw [mul_one]; exact he
    _ ≤ Real.sqrt N * ‖z‖ + d * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by positivity))
      (mul_le_mul_of_nonneg_left (Complex.im_le_norm z) hd)
    _ ≤ (2*(Real.sqrt N)^2)*‖z‖ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith
    _ = _ := by unfold z; ring

/-- The factorization used for a real step is a polynomial identity. -/
theorem needle_identity {n t : ℕ} (ht : t ≤ n) (p : ℝ[X]) (hp : p.natDegree < n+2)
    (he : ∀ i ∈ Icc 1 (n+1), p.eval (i:ℝ) = if i = t+1 then 1 else 0) :
    ∃ a : ℝ, p = cardinalStep n t * (1 + C a * (X - C ((t:ℝ)+1))) := by
  obtain ⟨a,ha⟩ := needle_factor ht p hp he
  refine ⟨a,Polynomial.funext fun x => ?_⟩
  rw [ha,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_sub,eval_X,eval_C]

lemma odd_two (n : ℕ) : (2*n+3).choose (n+1) ≤ 4*(2*n+1).choose n := by
  have h (r k : ℕ) : (r+1).choose (k+1) ≤ 2*r.choose (r/2) := by
    rw [Nat.choose_succ_succ, two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle k r) (Nat.choose_le_middle (k+1) r)
  have h1 := h (2*n+2) n
  have h2 := h (2*n+1) n
  rw [show (2*n+2)/2 = n+1 by omega] at h1
  rw [show (2*n+1)/2 = n by omega] at h2
  exact h1.trans ((Nat.mul_le_mul_left 2 h2).trans_eq (by ring))

end TriangleMoments.LagInterpolation
end
