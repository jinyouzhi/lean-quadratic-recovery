import Classification

/-! A boundary obstruction on the open probability simplex. Even the complete
family of squared signed sums has no uniform inverse modulus. -/

namespace OW04Local
open Finset Filter Topology
noncomputable section

variable {D : Row} {i j : ℕ} {t : ℝ}

/-- An impulse mixed with a constant background of height t on D. -/
def boundarySpike (D : Row) (i : ℕ) (t : ℝ) : Vec :=
  fun x => t + if x = i then 1 - (D.card : ℝ)*t else 0

/-- The interior of the simplex on D. Values outside D are irrelevant. -/
def positiveProbability (D : Row) (w : Vec) : Prop :=
  (∀ i ∈ D, 0 < w i) ∧ ∑ i ∈ D, w i = 1

lemma positiveProbability.good (hD : 3 ≤ D.card) {w : Vec}
    (hw : positiveProbability D w) : good D w :=
  ⟨fun k hk => (hw.1 k hk).le,
    hD.trans (card_le_card fun k hk => mem_filter.mpr ⟨hk,hw.1 k hk⟩)⟩

theorem boundary_probability (hi : i ∈ D) (ht : 0 < t) (ha : (D.card : ℝ)*t < 1) :
    positiveProbability D (boundarySpike D i t) := by
  constructor
  · intro k _
    unfold boundarySpike
    split <;> linarith
  simp [boundarySpike,sum_add_distrib,hi]

/-- The largest coordinate discrepancy is 1-nt, while the third largest
entry of the sum of the two inputs is 2t whenever n ≥ 3. -/
theorem boundary_coordinates (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (ha : (D.card : ℝ)*t < 1) :
    IsGreatest ((fun k => |boundarySpike D i t k - boundarySpike D j t k|) '' (D : Set ℕ))
      (1 - (D.card : ℝ)*t) ∧
    (∀ k ∈ D, 2*t ≤ boundarySpike D i t k + boundarySpike D j t k) ∧
    (D.filter fun k => 2*t < boundarySpike D i t k + boundarySpike D j t k) = {i,j} := by
  have hp := sub_pos.mpr ha
  refine ⟨⟨⟨i,hi,?_⟩,?_⟩,?_,?_⟩
  · simp [boundarySpike,hne,abs_of_pos hp]
  · rintro _ ⟨k,_,rfl⟩
    apply abs_le.mpr
    unfold boundarySpike
    split_ifs <;> constructor <;> linarith
  · intro k _
    unfold boundarySpike
    split_ifs <;> linarith
  ext k
  rw [mem_filter,mem_insert,mem_singleton]
  by_cases hki : k = i
  · subst k
    simp [boundarySpike,hi,hne]
    linarith
  by_cases hkj : k = j
  · subst k
    simp [boundarySpike,hj,hne.symm]
    linarith
  simp [boundarySpike,hki,hkj,two_mul]

private lemma split_pair (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (U : Row) (w : Vec) (hw : ∀ k, k ≠ i → k ≠ j → w k = t) :
    lin D U w = lin ((D.erase i).erase j) U (fun _ => t) +
      (if j ∈ U then -w j else w j) + (if i ∈ U then -w i else w i) := by
  unfold lin
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm,hj⟩)]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  have hh := mem_erase.mp hk
  rw [hw k (mem_erase.mp hh.2).1 hh.1]

private lemma boundary_row_formula (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (U : Row) (t : ℝ) :
    |lin D U (boundarySpike D i t)^2 - lin D U (boundarySpike D j t)^2| =
      if (i ∈ U ↔ j ∈ U) then 0 else
        |4*(1 - (D.card : ℝ)*t)*lin ((D.erase i).erase j) U (fun _ => t)| := by
  rw [split_pair (t:=t) hi hj hne U (boundarySpike D i t)
        (fun k hki _ => by simp [boundarySpike,hki]),
      split_pair (t:=t) hi hj hne U (boundarySpike D j t)
        (fun k _ hkj => by simp [boundarySpike,hkj])]
  by_cases hui : i ∈ U <;> by_cases huj : j ∈ U <;>
    simp [-abs_mul,hui,huj,boundarySpike,hne,hne.symm] <;>
    first | (apply abs_eq_abs.mpr; first | (left; ring1) | (right; ring1)) | ring1

/-- Exact worst case over all sign rows. A singleton row attains this value. -/
theorem boundary_readings (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (ht : 0 < t) (ha : (D.card : ℝ)*t < 1) :
    IsGreatest (Set.range fun U : Row =>
      |lin D U (boundarySpike D i t)^2 - lin D U (boundarySpike D j t)^2|)
      (4*(1 - (D.card : ℝ)*t)*(((D.card : ℝ)-2)*t)) := by
  let T := (D.erase i).erase j
  have hj' : j ∈ D.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hcard : (T.card : ℝ) = (D.card : ℝ) - 2 := by
    have hh : T.card + 2 = D.card := by
      unfold T
      have h₁ := card_erase_add_one hi
      have h₂ := card_erase_add_one hj'
      omega
    exact eq_sub_of_add_eq (by exact_mod_cast hh)
  have hp : 0 < 4*(1 - (D.card : ℝ)*t) := by linarith
  rw [← hcard]
  constructor
  · refine ⟨{i},?_⟩
    dsimp only
    rw [boundary_row_formula hi hj hne]
    have hsum : lin T {i} (fun _ => t) = (T.card : ℝ)*t := by
      rw [lin, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun k hk => ?_
      simp [(mem_erase.mp (mem_erase.mp hk).2).1]
    rw [ite_eq_right (by simp [hne.symm]), hsum, abs_of_nonneg (by positivity)]
  rintro _ ⟨U,rfl⟩
  dsimp only
  rw [boundary_row_formula hi hj hne]
  split
  · positivity
  rw [abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  calc
    _ ≤ ∑ k ∈ T, |if k ∈ U then -t else t| := abs_sum_le_sum_abs _ _
    _ = _ := by simp [apply_ite abs, abs_of_pos ht]

/-- Arbitrarily close readings on every sign row simultaneously, with
coordinate discrepancy approaching one. Both signals are strictly positive,
normalized, and belong to the original recovery class. -/
theorem boundary_pair (hD : 3 ≤ D.card) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w v : Vec, positiveProbability D w ∧ positiveProbability D v ∧
      good D w ∧ good D v ∧
      (∀ U : Row, |lin D U w^2 - lin D U v^2| < δ) ∧
      ∃ i ∈ D, 1/2 < |w i - v i| ∧ 1 - δ < |w i - v i| := by
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq (show 2 ≤ D.card by omega)
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hc
  have hi : i ∈ D := hP (mem_insert_self i {j})
  have hj : j ∈ D := hP (mem_insert_of_mem (mem_singleton_self j))
  let n := (D.card : ℝ)
  have hn : 3 ≤ n := by unfold n; exact_mod_cast hD
  have hn' : 0 < n := by linarith
  let t := min δ 1 / (8*n)
  have ht : 0 < t := by unfold t; positivity
  have hnt : n*t = min δ 1/8 := by unfold t; field_simp
  have hs : n*t ≤ 1/8 := by linarith only [hnt,min_le_right δ 1]
  have hs' : n*t ≤ δ/8 := by linarith only [hnt,min_le_left δ 1]
  have ha : n*t < 1 := by linarith
  have hw := boundary_probability hi ht ha
  have hv := boundary_probability hj ht ha
  refine ⟨_,_,hw,hv,hw.good hD,hv.good hD,?_,?_⟩
  · intro U
    apply lt_of_le_of_lt ((boundary_readings hi hj hne ht ha).2 ⟨U,rfl⟩)
    have hl : 0 ≤ (n-2)*t := mul_nonneg (by linarith) ht.le
    have hr : 4*(1-n*t) ≤ 4 := by nlinarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr hl)
    linarith
  obtain ⟨k,hk,he⟩ := (boundary_coordinates hi hj hne ha).1.1
  refine ⟨k,hk,?_⟩
  dsimp only at he
  rw [he]
  change 1/2 < 1 - n*t ∧ 1 - δ < 1 - n*t
  constructor <;> linarith

/-- Every positive reading tolerance forces any uniform error bound on the
open probability simplex to be at least one, even before an erasure. -/
theorem boundary_inverse_bound (hD : 3 ≤ D.card) (M : Finset Row)
    {δ b : ℝ} (hδ : 0 < δ)
    (h : ∀ w v : Vec, positiveProbability D w → positiveProbability D v →
      (∀ U ∈ M, |lin D U w^2 - lin D U v^2| < δ) →
        ∀ i ∈ D, |w i - v i| ≤ b) :
    1 ≤ b := by
  by_contra! hb
  obtain ⟨w,v,hw,hv,_,_,he,i,hi,_,hg⟩ :=
    boundary_pair hD (lt_min hδ (sub_pos.mpr hb))
  have hh := h w v hw hv (fun U _ => (he U).trans_le (min_le_left _ _)) i hi
  linarith only [hh,hg,min_le_right δ (1-b)]

/-- The exact supremum of coordinate errors at every positive tolerance is
the full diameter of the probability simplex, independently of the table. -/
theorem boundary_diameter (hD : 3 ≤ D.card) (M : Finset Row) {δ : ℝ} (hδ : 0 < δ) :
    IsLUB {r : ℝ | ∃ w v : Vec, positiveProbability D w ∧ positiveProbability D v ∧
      (∀ U ∈ M, |lin D U w^2 - lin D U v^2| < δ) ∧ ∃ i ∈ D, |w i - v i| = r} 1 := by
  constructor
  · rintro _ ⟨w,v,hw,hv,_,i,hi,rfl⟩
    have hmax {x : Vec} (hx : positiveProbability D x) : x i ≤ 1 :=
      (single_le_sum (f:=x) (fun k hk => (hx.1 k hk).le) hi).trans_eq hx.2
    exact abs_le.mpr ⟨by linarith [hw.1 i hi,hmax hv],by linarith [hv.1 i hi,hmax hw]⟩
  intro b hb
  exact boundary_inverse_bound hD M hδ fun w v hw hv he i hi =>
    hb ⟨w,v,hw,hv,he,i,hi,rfl⟩

/-- No right-vanishing modulus is possible on the open simplex. The table M
can also be the set of rows left after any deletions. -/
theorem no_uniform_inverse_modulus (hD : 3 ≤ D.card) (M : Finset Row) :
    ¬ ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ w v : Vec,
        positiveProbability D w → positiveProbability D v →
        (∀ U ∈ M, |lin D U w^2 - lin D U v^2| < δ) →
          ∀ i ∈ D, |w i - v i| ≤ ω δ := by
  rintro ⟨ω,hω,h⟩
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ω δ < 1 := hω.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hδ,hb⟩ := (hp.and hs).exists
  exact hb.not_ge (boundary_inverse_bound hD M hδ (h δ hδ))

end
end OW04Local
