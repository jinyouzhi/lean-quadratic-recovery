import Mathlib

/-! A coordinatewise form of a polyhedral error bound.

For a nonnegative vector x and a linear map B, a nonnegative kernel point
can be reached by only decreasing coordinates, at a cost controlled by
the residual. The proof strips a nonnegative kernel ray until a face is
reached on which compactness gives a positive minimum. -/

namespace OW04Local
open Finset
noncomputable section

theorem uniformBound {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (existsK : ∀ i, ∃ K : ℝ, 0 < K ∧ P i K)
    (mono : ∀ i K L, K ≤ L → P i K → P i L) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, P i K := by
  classical
  choose c hc h using existsK
  have hn : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => (hc i).le
  refine ⟨1 + ∑ i, c i, by linarith, fun i => mono i (c i) _ ?_ (h i)⟩
  have hi := single_le_sum (s := univ) (f := c) (fun j _ => (hc j).le) (mem_univ i)
  linarith

namespace ConeResidual
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def face (s : Finset ι) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ ∀ i, i ∉ s → x i = 0}

omit [Fintype ι] in
lemma closed_face (s : Finset ι) : IsClosed (face s) := by
  have h : face s = {x : ι → ℝ | 0 ≤ x} ∩
      ⋂ i, ⋂ (_ : i ∉ s), {x : ι → ℝ | x i = 0} := by
    ext x
    simp only [face,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [h]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

lemma unit_mem {s : Finset ι} {x : ι → ℝ} (hx : x ∈ face s) (hne : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 ∩ face s := by
  have hp := norm_pos_iff.mpr hne
  refine ⟨?_, smul_nonneg (by positivity) hx.1, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  · intro i hi
    simp [hx.2 i hi]

lemma coercive (B : (ι → ℝ) →ₗ[ℝ] E) (s : Finset ι)
    (h : ∀ x ∈ face s, B x = 0 → x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ face s, ‖x‖ ≤ K * ‖B x‖ := by
  let T := Metric.sphere (0 : ι → ℝ) 1 ∩ face s
  have ht : IsCompact T := (isCompact_sphere _ _).inter_right (closed_face s)
  by_cases hn : T.Nonempty
  · obtain ⟨u,hu,hu'⟩ := ht.exists_isMinOn hn
      B.continuous_of_finiteDimensional.norm.continuousOn
    have hp : 0 < ‖B u‖ := by
      apply norm_pos_iff.mpr
      intro he
      have huv := h u hu.2 he
      have hu1 := Metric.mem_sphere.mp hu.1
      simp [huv] at hu1
    refine ⟨‖B u‖⁻¹, by positivity, fun x hx => ?_⟩
    by_cases he : x = 0
    · simp [he]
    have hx' := norm_pos_iff.mpr he
    have hg : ‖B u‖ ≤ ‖B (‖x‖⁻¹ • x)‖ := hu' (unit_mem hx he)
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), le_inv_mul_iff₀ hx'] at hg
    rw [le_inv_mul_iff₀ hp, mul_comm]
    exact hg
  · refine ⟨1, by norm_num, fun x hx => ?_⟩
    have he : x = 0 := by
      by_contra hx'
      exact hn ⟨_, unit_mem hx hx'⟩
    simp [he]

omit [Fintype ι] in
lemma strip [DecidableEq ι] {s : Finset ι} {x y : ι → ℝ} (hx : x ∈ face s)
    (hy : y ∈ face s) (hne : y ≠ 0) :
    ∃ (i : s) (t : ℝ), 0 ≤ t ∧ x - t • y ∈ face (s.erase i.val) := by
  classical
  let S := s.filter fun i => 0 < y i
  have hs : S.Nonempty := by
    by_contra hs'
    apply hne
    ext i
    by_cases hi : i ∈ s
    · have h0 : ¬ 0 < y i := fun h => hs' ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      exact le_antisymm (le_of_not_gt h0) (hy.1 i)
    · exact hy.2 i hi
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun i => x i / y i) hs
  obtain ⟨hj',hp⟩ := mem_filter.mp hj
  refine ⟨⟨j,hj'⟩, x j / y j, div_nonneg (hx.1 j) hp.le, ?_, ?_⟩
  · intro i
    change 0 ≤ x i - x j / y j * y i
    apply sub_nonneg.mpr
    by_cases hi : i ∈ s
    · rcases (show 0 ≤ y i from hy.1 i).eq_or_lt with he|hi'
      · rw [← he,mul_zero]
        exact hx.1 i
      · exact (le_div_iff₀ hi').mp (hmin i (mem_filter.mpr ⟨hi,hi'⟩))
    · rw [hy.2 i hi,mul_zero]
      exact hx.1 i
  · intro i hi
    change x i - x j / y j * y i = 0
    by_cases he : i = j
    · rw [he,div_mul_cancel₀ _ hp.ne',sub_self]
    · have hi' : i ∉ s := fun hm => hi (mem_erase.mpr ⟨he,hm⟩)
      rw [hx.2 i hi', hy.2 i hi',mul_zero,sub_self]

def Bound (B : (ι → ℝ) →ₗ[ℝ] E) (s : Finset ι) (K : ℝ) : Prop :=
  ∀ x ∈ face s, ∃ y : ι → ℝ, 0 ≤ y ∧ y ≤ x ∧ B y = 0 ∧ ‖x - y‖ ≤ K * ‖B x‖

lemma bounded (B : (ι → ℝ) →ₗ[ℝ] E) (s : Finset ι) : ∃ K : ℝ, 0 < K ∧ Bound B s K := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ y ∈ face s, B y = 0 → y = 0
    · obtain ⟨K,hK,hb⟩ := coercive B s h
      exact ⟨K,hK,fun x hx => ⟨0, le_rfl,hx.1,map_zero _,by simpa using hb x hx⟩⟩
    push Not at h
    obtain ⟨y,hy,hB,hn⟩ := h
    have hsmall : ∀ i : s, ∃ K : ℝ, 0 < K ∧ Bound B (s.erase i.val) K :=
      fun i => ih _ (erase_ssubset i.property)
    obtain ⟨K,hK,hall⟩ := uniformBound _ hsmall (by
      intro i a b hab ha z hz
      obtain ⟨v,hv,hv',hb,hn⟩ := ha z hz
      exact ⟨v,hv,hv',hb,hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩)
    refine ⟨K,hK,fun x hx => ?_⟩
    obtain ⟨i,t,ht,hxi⟩ := strip hx hy hn
    obtain ⟨v,hv,hv',hb,hr⟩ := hall i (x - t • y) hxi
    refine ⟨v + t • y,add_nonneg hv (smul_nonneg ht hy.1),?_,?_,?_⟩
    · exact (le_sub_iff_add_le.mp hv')
    · simp [hb,hB]
    · rw [add_comm v, ← sub_sub]
      simpa [hB] using hr

/-- A positively supported kernel approximation with uniform linear error. -/
theorem approximate (B : (ι → ℝ) →ₗ[ℝ] E) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ι → ℝ, 0 ≤ x →
      ∃ y : ι → ℝ, 0 ≤ y ∧ y ≤ x ∧ B y = 0 ∧ ‖x - y‖ ≤ K * ‖B x‖ := by
  obtain ⟨K,hK,h⟩ := bounded B univ
  exact ⟨K,hK,fun x hx => h x ⟨hx,fun i hi => (hi (mem_univ i)).elim⟩⟩

end ConeResidual
end
end OW04Local
