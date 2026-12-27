import ConeResidual

/-! Stability of nonnegative real phase retrieval, including tables which
are not injective. The output points lie in a common exact fibre and are
coordinatewise dominated by the original inputs. -/
namespace OW04Local.Magnitude
open Finset
noncomputable section

variable {ι κ : Type*}

/-- Obtain u by discarding at most δ in each coordinate of x. -/
def Trim (δ : ℝ) (x u : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ u i ∧ u i ≤ x i ∧ x i ≤ u i + δ

def signedMap (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (p : κ → Bool) :
    ((ι ⊕ ι) → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun z j := A (z ∘ Sum.inl) j +
    (if p j then (1:ℝ) else -1) * A (z ∘ Sum.inr) j
  map_add' z t := by
    have hc (f : ι → ι ⊕ ι) : (z+t) ∘ f = z ∘ f + t ∘ f := rfl
    ext j
    simp only [hc, map_add,Pi.add_apply]
    ring
  map_smul' a z := by
    have hc (f : ι → ι ⊕ ι) : (a • z) ∘ f = a • (z ∘ f) := rfl
    ext j
    simp only [hc, map_smul, RingHom.id_apply, Pi.smul_apply,smul_eq_mul]
    ring

lemma signs (a b : ℝ) :
    ∃ s : Bool, |a + (if s then (1:ℝ) else -1) * b| = |(|a| - |b|)| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · exact ⟨false,by simp [abs_of_nonneg ha,abs_of_nonneg hb,sub_eq_add_neg]⟩
  · exact ⟨true,by simp [abs_of_nonneg ha,abs_of_nonpos hb]⟩
  · refine ⟨true,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonneg hb]
    simp only [ite_true,one_mul,neg_sub_left,abs_neg,add_comm]
  · refine ⟨false,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonpos hb]
    simp only [Bool.false_eq_true,ite_false,neg_mul,one_mul,← sub_eq_add_neg]
    rw [neg_sub_neg,abs_sub_comm]

lemma fromSquares {a b ε : ℝ} (he : 0 ≤ ε) (h : |a^2-b^2| ≤ ε^2) :
    |(|a| - |b|)| ≤ ε := by
  rw [← sq_le_sq₀ (abs_nonneg _) he, sq_abs]
  apply le_trans _ h
  rw [← sq_abs a,← sq_abs b, sq_sub_sq,abs_mul, abs_of_nonneg
      (show 0 ≤ |a|+|b| by positivity),← sq_abs (|a|-|b|),sq]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_sub (|a|) (|b|)) (abs_nonneg _)

variable [Fintype ι] [Fintype κ]

private def Control (B : ((ι ⊕ ι) → ℝ) →ₗ[ℝ] (κ → ℝ)) (K : ℝ) : Prop :=
  ∀ x : (ι ⊕ ι) → ℝ, 0 ≤ x → ∃ y : (ι ⊕ ι) → ℝ,
    0 ≤ y ∧ y ≤ x ∧ B y = 0 ∧ ‖x - y‖ ≤ K * ‖B x‖

private lemma allSigns (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p, Control (signedMap A p) K := by
  classical
  apply uniformBound (fun p K => Control (signedMap A p) K)
  · exact fun p => ConeResidual.approximate _
  · intro p a b hab ha x hx
    obtain ⟨v,hv,hv',hb,hn⟩ := ha x hx
    exact ⟨v,hv,hv',hb,hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

/-- A common exact fibre is close in the positive orthant, with a
constant depending only on the fixed real measurement matrix. -/
theorem near_fibre (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y →
      (∀ j, |(|A x j| - |A y j|)| ≤ ε) →
      ∃ u v, Trim (K*ε) x u ∧ Trim (K*ε) y v ∧ ∀ j, A u j ^ 2 = A v j ^ 2 := by
  obtain ⟨K,hK,hb⟩ := allSigns A
  refine ⟨K,hK,?_⟩
  intro ε he x y hx hy hd
  choose p hp using fun j => signs (A x j) (A y j)
  let z : ι ⊕ ι → ℝ := Sum.elim x y
  have hz : 0 ≤ z := by
    rintro (i|i)
    · exact hx i
    · exact hy i
  have hs : ‖signedMap A p z‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg he).mpr
    intro j
    rw [Real.norm_eq_abs]
    change |A x j + (if p j then (1:ℝ) else -1) * A y j| ≤ ε
    exact (hp j).trans_le (hd j)
  obtain ⟨w,hw,hle,hz',hd'⟩ := hb p z hz
  have hall : Trim (K*ε) z w := by
    have hn := hd'.trans (mul_le_mul_of_nonneg_left hs hK.le)
    intro i
    refine ⟨hw i,hle i,?_⟩
    have hi := (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le he)).mp hn i
    rw [Real.norm_eq_abs,Pi.sub_apply] at hi
    linarith [(abs_le.mp hi).2]
  refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, fun i => hall (.inl i), fun i => hall (.inr i), ?_⟩
  intro j
  have hg := congrFun hz' j
  change A (w ∘ Sum.inl) j + (if p j then (1:ℝ) else -1) * A (w ∘ Sum.inr) j = 0 at hg
  split at hg
  · rw [show A (w ∘ Sum.inl) j = -A (w ∘ Sum.inr) j by linarith,neg_sq]
  · rw [show A (w ∘ Sum.inl) j = A (w ∘ Sum.inr) j by linarith]

/-- With square readings one takes the square root of the noise floor. -/
theorem near_fibre_square (A : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y →
      (∀ j, |A x j ^ 2 - A y j ^ 2| ≤ ε^2) →
      ∃ u v, Trim (K*ε) x u ∧ Trim (K*ε) y v ∧ ∀ j, A u j ^ 2 = A v j ^ 2 := by
  obtain ⟨K,hK,h⟩ := near_fibre A
  exact ⟨K,hK,fun ε he x y hx hy hd => h ε he x y hx hy (fun j => fromSquares he (hd j))⟩

end
end OW04Local.Magnitude
