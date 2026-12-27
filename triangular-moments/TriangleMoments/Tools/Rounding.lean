import Mathlib

namespace TriangleMoments

/-! Fixed-grid quantization. The two inputs share a common scale.
The grid stays fixed. A bad coordinate excludes little of the available interval. -/
noncomputable section
namespace FixedGrid
open MeasureTheory
variable {x y t : ℝ}

def rnd (x : ℝ) : ℤ := ⌊x+1/2⌋

def bad (x y : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc (1/2:ℝ) 1 ∧ rnd (t*x) ≠ rnd (t*y)}

theorem threshold (h : rnd x < rnd y) : ∃ n : ℤ, x ≤ n-1/2 ∧ (n:ℝ)-1/2 ≤ y := by
  have hl : (⌊x+1/2⌋:ℝ)+1 ≤ (⌊y+1/2⌋:ℝ) := by
    exact_mod_cast (show ⌊x+1/2⌋+1 ≤ ⌊y+1/2⌋ from h)
  refine ⟨⌊y+1/2⌋,?_,?_⟩
  · linarith only [hl,Int.lt_floor_add_one (x+1/2)]
  · linarith only [Int.floor_le (y+1/2)]

theorem abs_half (n : ℤ) : ∃ j : ℕ, |(n:ℝ)-1/2| = (j:ℝ)+1/2 := by
  rcases le_or_gt n 0 with hn|hn
  · refine ⟨(-n).toNat,?_⟩
    have he : (((-n).toNat):ℝ) = -(n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -n by omega)
    have h : (n:ℝ) ≤ 0 := by exact_mod_cast hn
    rw [he,abs_of_nonpos (by linarith : (n:ℝ)-1/2 ≤ 0)]
    ring
  · refine ⟨(n-1).toNat,?_⟩
    have he : (((n-1).toNat):ℝ) = (n:ℝ)-1 := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n-1 by omega)
    have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [he,abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-1/2)]
    ring

theorem boundary (h : rnd x < rnd y) :
    ∃ j : ℕ, (j:ℝ)+1/2 ≤ max |x| |y| ∧ max |x| |y| ≤ (j:ℝ)+1/2 + |x-y| := by
  obtain ⟨n,hx,hy⟩ := threshold h
  obtain ⟨j,hj⟩ := abs_half n
  refine ⟨j,?_⟩
  rw [← hj]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,max_le ?_ ?_⟩
  · linarith only [le_max_left |x| |y|,neg_le_abs x,hx]
  · linarith only [le_max_right |x| |y|,le_abs_self y,hy]
  · linarith only [abs_sub_abs_le_abs_sub x ((n:ℝ)-1/2),
      abs_of_nonpos (by linarith : x-((n:ℝ)-1/2) ≤ 0),neg_le_abs (x-y),hy]
  · linarith only [abs_sub_abs_le_abs_sub y ((n:ℝ)-1/2),
      abs_of_nonneg (by linarith : 0 ≤ y-((n:ℝ)-1/2)),neg_le_abs (x-y),hx]

theorem locate (ht : t ∈ bad x y) :
    ∃ j : ℕ, (j:ℝ)+1/2 ≤ t*max |x| |y| ∧ t*max |x| |y| ≤ (j:ℝ)+1/2 + |x-y| := by
  obtain ⟨⟨h1,h2⟩,hne⟩ := ht
  have ht0 : 0 ≤ t := by linarith
  have h : ∃ j : ℕ, (j:ℝ)+1/2 ≤ max |t*x| |t*y| ∧ max |t*x| |t*y| ≤
      (j:ℝ)+1/2 + |t*x-t*y| := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact boundary h
    · rw [max_comm,abs_sub_comm]
      exact boundary h
  rw [← mul_sub,abs_mul,abs_mul,abs_mul,abs_of_nonneg ht0,← mul_max_of_nonneg _ _ ht0] at h
  obtain ⟨j,hj,hj'⟩ := h
  exact ⟨j,hj,hj'.trans (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) h2) _)⟩

theorem volume_bound (x y : ℝ) :
    volume (bad x y) ≤ ENNReal.ofReal (2 * |x-y|) := by
  let r := max |x| |y|
  rcases (bad x y).eq_empty_or_nonempty with he|hne
  · simp [he]
  have h1 : 1/2 ≤ r := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨j,hj,_⟩ := locate ht
    have h := mul_le_of_le_one_left (show 0 ≤ r from (abs_nonneg _).trans (le_max_left _ _)) ht.1.2
    change (j:ℝ)+1/2 ≤ t*r at hj
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hr : 0 < r := by linarith
  let J := Finset.range (⌊r-1/2⌋₊+1)
  let I (j : ℕ) := Set.Icc (((j:ℝ)+1/2)/r) (((j:ℝ)+1/2+|x-y|)/r)
  have hsub : bad x y ⊆ ⋃ j ∈ J, I j := by
    intro t ht
    obtain ⟨j,hj,hj'⟩ := locate ht
    have he : (j:ℝ)+1/2 ≤ r := hj.trans (mul_le_of_le_one_left hr.le ht.1.2)
    have hJ : j ∈ J := Finset.mem_range_succ_iff.mpr (Nat.le_floor (by linarith))
    exact Set.mem_iUnion₂.mpr ⟨j,hJ,(div_le_iff₀ hr).mpr hj,(le_div_iff₀ hr).mpr hj'⟩
  have hvol (j : ℕ) : volume (I j) = ENNReal.ofReal (|x-y|/r) := by
    unfold I
    rw [Real.volume_Icc,← sub_div,add_sub_cancel_left]
  apply (measure_mono hsub).trans
  apply (measure_biUnion_finset_le J I).trans
  simp_rw [hvol]
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,div_le_iff₀ hr,mul_right_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold J
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith only [h1,Nat.floor_le (by linarith : 0 ≤ r-1/2)]

end FixedGrid
end

end TriangleMoments
