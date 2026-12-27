import Mathlib

/-! A constraint on the first odd coefficient of a binomial transform.
At 2πi the exponential generating function of the transform vanishes.
The imaginary parts of the odd comparison terms have one sign. -/

noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset

/-- This transform multiplies the exponential generating function
by 1 + exp(−z/2). -/
def binMix (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k + ∑ r ∈ range (k+1), (k.choose r:ℝ)*(-1/2:ℝ)^r*u (k-r)

private def mixTerm (z : ℂ) (u : ℕ → ℝ) (k : ℕ) : ℂ :=
  z^k / (k.factorial:ℂ) * (u k:ℂ)

/-- Single contribution to the Cauchy product, including r = 0 and r = k. -/
private lemma mix_factor {k r : ℕ} (hr : r ≤ k) (z : ℂ) (u : ℕ → ℝ) :
    z^k / (k.factorial:ℂ) * ((k.choose r:ℂ)*(-1/2:ℂ)^r*(u (k-r):ℂ)) =
      ((-1/2:ℂ)*z)^r / (r.factorial:ℂ) * mixTerm z u (k-r) := by
  have hf : (k.choose r:ℂ) * r.factorial * (k-r).factorial = (k.factorial:ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hp : z^k = z^r * z^(k-r) := by rw [← pow_add,Nat.add_sub_of_le hr]
  have hn (n : ℕ) : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mixTerm,mul_pow,hp]
  field_simp [hn k,hn r,hn (k-r)]
  rw [← hf]
  ring

private lemma mix_cauchy (z : ℂ) (u : ℕ → ℝ) (k : ℕ) :
    mixTerm z (binMix u) k = mixTerm z u k +
      ∑ r ∈ range (k+1), ((-1/2:ℂ)*z)^r / (r.factorial:ℂ) * mixTerm z u (k-r) := by
  conv_lhs => rw [mixTerm,binMix,Complex.ofReal_add,Complex.ofReal_sum,mul_add,mul_sum]
  refine congrArg (mixTerm z u k + ·) (sum_congr rfl fun r hr => ?_)
  push_cast
  exact mix_factor (Nat.lt_succ_iff.mp (mem_range.mp hr)) z u

private lemma mix_vanish (u : ℕ → ℝ) (hu : ∃ K : ℕ, ∀ k, K < k → u k = 0) :
    HasSum (mixTerm ((↑(2*Real.pi : ℝ):ℂ)*Complex.I) (binMix u)) 0 := by
  let z := (↑(2*Real.pi : ℝ):ℂ)*Complex.I
  have hf : HasSum (fun r : ℕ => ((-1/2:ℂ)*z)^r / (r.factorial:ℂ)) (-1) := by
    have he := NormedSpace.expSeries_div_hasSum_exp ((-1/2:ℂ)*z)
    have hz : (-1/2:ℂ)*z = -((Real.pi:ℂ)*Complex.I) := by
      unfold z
      push_cast
      ring
    rw [← Complex.exp_eq_exp_ℂ,hz,Complex.exp_neg_pi_mul_I] at he
    rw [hz]
    exact he
  have hg : Summable (mixTerm z u) := by
    obtain ⟨K,hK⟩ := hu
    apply summable_of_ne_finset_zero (s:=range (K+1))
    intro k hk
    simp only [mem_range] at hk
    simp [mixTerm,hK k (by omega)]
  have hc := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.norm
  rw [hf.tsum_eq,neg_one_mul] at hc
  have h := hg.hasSum.add hc
  rw [add_neg_cancel] at h
  exact h.congr_fun (mix_cauchy z u)

/-- Each imaginary part of the comparison sequence is nonnegative.
Keep just the term at degree one. -/
private lemma mix_sign (x : ℝ) (hx : 0 ≤ x) (β : ℕ → ℝ)
    (hβ : ∀ j : ℕ, 0 ≤ (-1:ℝ)^j * β (2*j+1)) (k : ℕ) :
    (if k = 1 then x*β 1 else 0) ≤ (mixTerm ((x:ℂ)*Complex.I) β k).im := by
  have he : mixTerm ((x:ℂ)*Complex.I) β k =
      ((↑(x^k / k.factorial * β k : ℝ)):ℂ) * Complex.I^k := by
    rw [mixTerm,mul_pow]
    push_cast
    ring
  rw [he,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  by_cases hk : k = 1
  · subst k
    simp
  rw [ite_eq_right hk]
  have heven (j : ℕ) : Complex.I^(2*j) = (↑((-1:ℝ)^j):ℂ) := by
    rw [pow_mul,Complex.I_sq]
    push_cast
    rfl
  obtain ⟨j,h|h⟩ : ∃ j : ℕ, k = 2*j ∨ k = 2*j+1 :=
    ⟨k/2,by omega⟩
  · rw [h,heven,Complex.ofReal_im,mul_zero]
  rw [h,pow_succ Complex.I,heven,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_one,add_zero]
  apply le_trans (mul_nonneg (by positivity : 0 ≤ x^(2*j+1)/((2*j+1).factorial:ℝ)) (hβ j))
  exact le_of_eq (by ring)

private lemma mix_error (x : ℝ) (hx : 0 ≤ x) (D : ℝ) {u β : ℕ → ℝ} {ε : ℝ}
    (k : ℕ) (hk : |binMix u k - β k| ≤ D^(k+1)*ε) :
    (mixTerm ((x:ℂ)*Complex.I) β k).im ≤ (mixTerm ((x:ℂ)*Complex.I) (binMix u) k).im +
      ((x*D)^k / (k.factorial:ℝ)) * (D*ε) := by
  rw [← sub_le_iff_le_add',← Complex.sub_im]
  apply (Complex.im_le_norm _).trans
  rw [mixTerm,mixTerm,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_div,norm_pow,
    norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg hx,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ x^k/(k.factorial:ℝ))).trans
  rw [pow_succ D,mul_pow]
  exact le_of_eq (by ring)

/-- The first odd comparison coefficient is bounded independently of
the length of the input sequence. The proof only sums the transformed
sequence and the exponential error majorant. -/
theorem mix_lower (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u β : ℕ → ℝ) (ε : ℝ), 0 ≤ ε →
      (∃ K : ℕ, ∀ k, K < k → u k = 0) →
      (∀ j : ℕ, 0 ≤ (-1:ℝ)^j * β (2*j+1)) →
      (∀ k : ℕ, |binMix u k - β k| ≤ D^(k+1)*ε) → β 1 ≤ C*ε := by
  let x := 2*Real.pi
  have hx : 0 < x := by unfold x; positivity
  have hd : 0 < D := by linarith
  refine ⟨Real.exp (x*D)*D/x,by positivity,?_⟩
  intro u β ε _hε hu hβ h
  have ht : HasSum (fun k : ℕ => if k = 1 then x*β 1 else 0) (x*β 1) :=
    hasSum_ite_eq 1 _
  have hz : HasSum (fun k => (mixTerm ((x:ℂ)*Complex.I) (binMix u) k).im) 0 :=
    Complex.hasSum_im (mix_vanish u hu)
  have he := (NormedSpace.expSeries_div_hasSum_exp (x*D)).mul_right (D*ε)
  rw [← Real.exp_eq_exp_ℝ] at he
  have hs := hasSum_le (fun k =>
    (mix_sign x hx.le β hβ k).trans (mix_error x hx.le D k (h k))) ht (hz.add he)
  rw [zero_add] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀' hx,mul_assoc (Real.exp (x*D)) D ε]
  exact hs

end TriangleMoments.LagInterpolation
end
