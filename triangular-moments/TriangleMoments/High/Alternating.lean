import TriangleMoments.Tools.Rounding

/-! Alternating, strictly interior rounding errors on a geometric sequence. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open FixedGrid

private lemma round_of_residue {x e : ℝ} (he : |e| < 1/2)
    (hz : ∃ z : ℤ, x - e = (z:ℝ)) : (rnd x:ℝ) = x - e := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  have hr : rnd x = z := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [hr,hz]

theorem integer_round (n : ℕ) : (rnd (n:ℝ):ℝ) = (n:ℝ) := by
  simpa using round_of_residue (x:=n) (e:=0) (by norm_num) ⟨n,by simp⟩

/-- Taking (N+1)v integral makes multiplication by N negate the
fractional residue modulo one. No rounding ties arise. -/
theorem alternating_round {N : ℕ} (hN : 4 ≤ N) :
    ∃ c v : ℝ, 0 < c ∧ c ≤ 2 ∧ 1/6 ≤ v ∧ v < 1/2 ∧
      ∀ s < N, (rnd ((N:ℝ)^(N-1-s)*c):ℝ) = (N:ℝ)^(N-1-s)*c - v*(-1:ℝ)^s := by
  let m := (N+1)/3
  let v := (m:ℝ)/((N:ℝ)+1)
  let c := 1+v*(-1:ℝ)^(N-1)
  have hv : 1/6 ≤ v := by
    have h : (N:ℝ)+1 ≤ 6*(m:ℝ) := by
      exact_mod_cast (show N+1 ≤ 6*m by unfold m; omega)
    unfold v
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hv' : v < 1/2 := by
    have h : 2*(m:ℝ) < (N:ℝ)+1 := by
      exact_mod_cast (show 2*m < N+1 by unfold m; omega)
    unfold v
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hm : ((N:ℝ)+1)*v = (m:ℝ) := by unfold v; field_simp
  have hsmall (s : ℕ) : |v*(-1:ℝ)^s| < 1/2 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg (by linarith)]
    exact hv'
  have hz (k s : ℕ) (hks : k+s = N-1) :
      ∃ z : ℤ, (N:ℝ)^k*c - v*(-1:ℝ)^s = (z:ℝ) := by
    induction k generalizing s with
    | zero =>
      have hs : s = N-1 := by omega
      exact ⟨1, by simp [c,hs]⟩
    | succ k ih =>
      obtain ⟨z,he⟩ := ih (s+1) (by omega)
      refine ⟨(N:ℤ)*z-(m:ℤ)*(-1:ℤ)^s,?_⟩
      push_cast
      rw [← he,← hm,pow_succ,pow_succ]
      ring
  obtain ⟨hl,hu⟩ := abs_lt.mp (hsmall (N-1))
  refine ⟨c,v,by unfold c; linarith,by unfold c; linarith,hv,hv',?_⟩
  intro s hs
  exact round_of_residue (hsmall s) (hz (N-1-s) s (by omega))

end TriangleMoments.LagInterpolation
end
