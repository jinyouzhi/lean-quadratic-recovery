import AlphabetBound

/-! A single check symbol attains the counting bound. Addition in Fin q
is modulo q, so the construction applies to composite alphabet sizes. -/

namespace OW04Local
open Finset
noncomputable section

variable {D : Row} {M : Finset Row} {n q : ℕ} [NeZero q]

/-- Write the label in n base-q digits, least significant digit first.
Prepend the negative sum of the digits as the check symbol. -/
def checkWord (u : Fin (q^n)) : Fin (n+1) → Fin q :=
  let d : Fin n → Fin q := finFunctionFinEquiv.symm u
  Fin.cons (-(∑ k, d k)) d

theorem checkWord_sum (u : Fin (q^n)) : (∑ k, checkWord u k) = 0 := by
  rw [Fin.sum_univ_succ]
  simp [checkWord]

/-- The n message symbols alone determine the label. -/
theorem checkWord_injective :
    Function.Injective (checkWord (n:=n) (q:=q)) := by
  intro u v h
  apply (finFunctionFinEquiv (n:=n) (m:=q)).symm.injective
  funext k
  simpa [checkWord] using congrFun h k.succ

/-- Distinct labels differ in at least two places, since deleting even
the only differing coordinate would contradict the common sum. -/
theorem checkWord_distance {u v : Fin (q^n)} (hne : u ≠ v) :
    ∃ k l : Fin (n+1), k ≠ l ∧ checkWord u k ≠ checkWord v k ∧
      checkWord u l ≠ checkWord v l := by
  have hd : checkWord u ≠ checkWord v := fun he => hne (checkWord_injective he)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hd
  have hother : ∃ l : Fin (n+1), k ≠ l ∧ checkWord u l ≠ checkWord v l := by
    by_contra! hall
    have ht : (∑ l ∈ univ.erase k, checkWord u l) = ∑ l ∈ univ.erase k, checkWord v l :=
      sum_congr rfl fun l hl => hall l (mem_erase.mp hl).1.symm
    have hs := (checkWord_sum u).trans (checkWord_sum v).symm
    rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (checkWord v) (mem_univ k), ht] at hs
    exact hk (add_right_cancel hs)
  obtain ⟨l,hkl,hl⟩ := hother
  exact ⟨k,l,hkl,hk,hl⟩

/-- Use the natural representatives 0 through q−1 as real coefficients. -/
def checkRows (label : ℕ → Fin (q^n)) (k : Fin (n+1)) (i : ℕ) : ℝ :=
  ((checkWord (label i) k).val : ℝ)

theorem checkRows_bounded (label : ℕ → Fin (q^n)) :
    boundedSquares D q (checkRows label) := by
  intro k
  refine ⟨(univ : Finset (Fin q)).image (fun t => (t.val : ℝ)^2),?_,fun i _ => ?_⟩
  · exact card_image_le.trans (by simp)
  · exact mem_image.mpr ⟨checkWord (label i) k, mem_univ _, rfl⟩

theorem checkRows_separate (label : ℕ → Fin (q^n)) (hinj : Set.InjOn label ↑D) :
    separatesTwice D univ (checkRows label) := by
  intro i hi j hj hne
  have hd : label i ≠ label j := fun e => hne (hinj hi hj e)
  obtain ⟨k,l,hkl,hk,hl⟩ := checkWord_distance hd
  have lift (t : Fin (n+1)) (ht : checkWord (label i) t ≠ checkWord (label j) t) :
      checkRows label t i ^ 2 ≠ checkRows label t j ^ 2 := by
    intro e
    apply ht
    apply Fin.ext
    unfold checkRows at e
    exact Nat.cast_injective (R:=ℝ) ((sq_eq_sq₀ (by positivity) (by positivity)).mp e)
  exact ⟨k,mem_univ _,l,mem_univ _,hkl,lift k hk,lift l hl⟩

theorem checkRows_recover (hD : 3 ≤ D.card) (hM : M.Nonempty) (h : recovers D M)
    (label : ℕ → Fin (q^n)) (hinj : Set.InjOn label ↑D) :
    augmentedRecovers D M univ (checkRows label) :=
  (augmented_iff hD hM h).mpr (checkRows_separate label hinj)

end
end OW04Local
