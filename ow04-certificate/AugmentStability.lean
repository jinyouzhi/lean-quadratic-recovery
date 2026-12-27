import RowStability

/-! Uniform stability of the augmented schemes and a matching small-signal
lower bound. The constants depend on the chosen finite measurement family. -/
namespace OW04Local
open Finset
noncomputable section
variable {ι : Type*} {D : Row} {M : Finset Row} {J : Finset ι} {A : ι → Vec}

/-- A uniform inverse estimate, with one constant for all erasures. -/
def stableAfterErase (D : Row) (J : Finset ι) (A : ι → Vec) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e ∈ J, ∀ ε : ℝ, 0 ≤ ε → ∀ w v : Vec,
    (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
    (∀ k ∈ J, k ≠ e → |weighted D (A k) w ^ 2 - weighted D (A k) v ^ 2| ≤ ε^2) →
    ∀ i ∈ D, |w i-v i| ≤ K*ε

theorem augmented_stability (h : augmentedRecovers D M J A) :
    stableAfterErase D (M.disjSum J) (Sum.elim rowSigns A) := by
  classical
  obtain ⟨K,hK,hn⟩ := erase_near D (M.disjSum J) (Sum.elim rowSigns A)
  refine ⟨K,hK,?_⟩
  intro e he ε he' w v hw hv hd
  obtain ⟨u,t,hu,ht,hm⟩ := hn e he ε he' w v hw hv
    (fun k hk => hd k (mem_erase.mp hk).2 (mem_erase.mp hk).1)
  apply hu.common ht
  apply h e he u t (fun i hi => (hu i hi).1) (fun i hi => (ht i hi).1)
  · intro U hU hne
    have hm' := hm (.inl U) (mem_erase.mpr ⟨hne,mem_disjSum.mpr (by simpa using hU)⟩)
    simpa only [Sum.elim_inl,signs_weighted] using hm'
  · intro k hk hne
    exact hm (.inr k) (mem_erase.mpr ⟨hne,mem_disjSum.mpr (by simpa using hk)⟩)

theorem augmented_stability_iff :
    stableAfterErase D (M.disjSum J) (Sum.elim rowSigns A) ↔ augmentedRecovers D M J A := by
  refine ⟨?_,augmented_stability⟩
  rintro ⟨K,_,h⟩ e he w v hw hv hb ha i hi
  have hp : ∀ k ∈ M.disjSum J, k ≠ e →
      |weighted D (Sum.elim rowSigns A k) w ^ 2 -
        weighted D (Sum.elim rowSigns A k) v ^ 2| ≤ (0:ℝ)^2 := by
    rintro (U|k) hk hne
    · have hU : U ∈ M := by simpa using hk
      simp [signs_weighted,hb U hU hne]
    · have hk' : k ∈ J := by simpa using hk
      simp [ha k hk' hne]
  have hl := h e he 0 le_rfl w v hw hv hp i hi
  simpa [sub_eq_zero] using hl

/-- A sharpness example at every scale, already with full positive support.
The readings differ by at most ε² even before a row is removed. -/
theorem square_root_lower (D : Row) (J : Finset ι) (A : ι → Vec) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ w v : Vec,
      (∀ i ∈ D, 0 < w i ∧ 0 < v i ∧ |w i - v i| = c * ε) ∧
      (∀ k ∈ J, |weighted D (A k) w ^ 2 - weighted D (A k) v ^ 2| ≤ ε^2) := by
  let b := fun k => ∑ i ∈ D, A k i
  let L := 1 + ∑ k ∈ J, |b k|
  have hp : 0 < L := by unfold L; positivity
  have hle (k) (hk : k ∈ J) : |b k| ≤ L := by
    refine (single_le_sum (s:=J) (f:=fun j => |b j|) (fun _ _ => abs_nonneg _) hk).trans ?_
    unfold L
    linarith
  let c := 1/(2*L)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun ε he => ⟨fun _ => 2*(c*ε), fun _ => c*ε, ?_,?_⟩⟩
  · intro i _
    exact ⟨by positivity, by positivity,
      by rw [show 2*(c*ε)-c*ε=c*ε by ring,abs_of_pos (by positivity)]⟩
  intro k hk
  have hconst (z : ℝ) : weighted D (A k) (fun _ => z) = b k*z := by
    unfold b weighted
    rw [sum_mul]
  rw [hconst,hconst]
  have hsmall : |b k * (c*ε)| ≤ ε/2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < c*ε)]
    apply (mul_le_mul_of_nonneg_right (hle k hk) (by positivity : 0 ≤ c*ε)).trans
    unfold c
    apply le_of_eq
    field_simp
  have hs := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  rw [sq_abs] at hs
  rw [show (b k*(2*(c*ε)))^2 - (b k*(c*ε))^2 = 3*(b k*(c*ε))^2 by ring,
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ε]

end
end OW04Local
