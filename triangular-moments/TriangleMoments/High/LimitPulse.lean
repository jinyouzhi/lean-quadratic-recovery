import TriangleMoments.High.LimitBlock

/-! Two placements of opposite blocks produce targets of opposite signs.
The four blocks may overlap between signals, never within one signal. -/
noncomputable section
namespace TriangleMoments.Risk.Blocks
open Finset Moments FixedGrid

variable {N m : ℕ} {s t : Finset ℕ} {u : ℝ}

private def cut (N i j : ℕ) : ℝ := if i+j ≤ N then 1 else 0

private lemma cut_symm (N i j : ℕ) : cut N i j = cut N j i := by
  rw [cut,cut,Nat.add_comm]

private theorem Pair.target (h : Pair N m s t) (u c : ℝ)
    (hl : ∀ i ∈ s, ∀ j ∈ s, cut N i j = 1)
    (hr : ∀ i ∈ t, ∀ j ∈ t, cut N i j = 0)
    (hc : ∀ i ∈ s, ∀ j ∈ t, cut N i j = c) :
    triangular N (pulse s t u) = (1-2*c)*(m:ℝ)^2*u^2 := by
  let f (i : ℕ) := ∑ j ∈ Icc 1 N, pulse s t u j * cut N i j
  have he : triangular N (pulse s t u) =
      ∑ i ∈ Icc 1 N, pulse s t u i * f i := by
    rw [←Interpolation.triangle,Interpolation.statistic]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold cut
    ring
  have hs : (∑ i ∈ s, f i) = (m:ℝ)*(u*((m:ℝ)-m*c)) := by
    calc
      _ = ∑ _i ∈ s, u*((m:ℝ)-m*c) := by
        refine sum_congr rfl fun i hi => ?_
        unfold f
        rw [h.pulse_sum]
        rw [sum_congr rfl (hl i hi), sum_congr rfl (hc i hi)]
        simp [h.card_left,h.card_right]
      _ = _ := by rw [sum_const,nsmul_eq_mul,h.card_left]
  have ht : (∑ i ∈ t, f i) = (m:ℝ)*(u*(m*c)) := by
    calc
      _ = ∑ _i ∈ t, u*(m*c) := by
        refine sum_congr rfl fun i hi => ?_
        have hc' : ∀ j ∈ s, cut N i j = c :=
          fun j hj => (cut_symm N i j).trans (hc j hj i hi)
        unfold f
        rw [h.pulse_sum]
        rw [sum_congr rfl hc',sum_congr rfl (hr i hi)]
        simp [h.card_left]
      _ = _ := by rw [sum_const,nsmul_eq_mul,h.card_right]
  rw [he,h.pulse_sum,hs,ht]
  ring

/-- The left block of the first input contributes a full m by m square,
and its cross terms vanish. In the second input both cross rectangles
contribute, changing the sign of the target. Both records are zero. -/
theorem unit_mem (hN : 3 ≤ N) (hm : 1 ≤ m) (hw : 4*m ≤ N+1)
    (hu : 0 ≤ u) (hs : 4*m*u^2 < (N:ℝ)) :
    2*(m:ℝ)^2*u^2 ∈ unitGaps N := by
  let s₁ := Icc m (2*m-1)
  let t₁ := Icc (N-m+1) N
  let s₂ := Icc 1 m
  let t₂ := Icc (N-2*m+1) (N-m)
  have h₁ : Pair N m s₁ t₁ := by
    constructor
    · exact Icc_subset_Icc hm (by omega)
    · exact Icc_subset_Icc (by omega) le_rfl
    · unfold s₁; rw [Nat.card_Icc]; omega
    · unfold t₁; rw [Nat.card_Icc]; omega
  have h₂ : Pair N m s₂ t₂ := by
    constructor
    · exact Icc_subset_Icc le_rfl (by omega)
    · exact Icc_subset_Icc (by omega) (by omega)
    · unfold s₂; rw [Nat.card_Icc]; omega
    · unfold t₂; rw [Nat.card_Icc]; omega
  have a : triangular N (pulse s₁ t₁ u) = (1-2*0)*(m:ℝ)^2*u^2 := by
    apply h₁.target
    all_goals
      intro i hi j hj
      simp only [s₁,t₁,mem_Icc] at hi hj
      unfold cut
      split <;> first | rfl | omega
  have d : triangular N (pulse s₂ t₂ u) = (1-2*1)*(m:ℝ)^2*u^2 := by
    apply h₂.target
    all_goals
      intro i hi j hj
      simp only [s₂,t₂,mem_Icc] at hi hj
      unfold cut
      split <;> first | rfl | omega
  refine ⟨_,_,h₁.balanced u,h₂.balanced u,
    (h₁.unit_zero hN hu hs).trans (h₂.unit_zero hN hu hs).symm,?_⟩
  rw [a,d]
  have hv : 0 ≤ (m:ℝ)^2*u^2 := by positivity
  rw [abs_of_nonneg (by linarith only [hv])]
  ring

end TriangleMoments.Risk.Blocks
end
