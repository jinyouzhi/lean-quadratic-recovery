import TriangleMoments.Tools.Rounding

/-! A common scale for any countable collection of pairs of readouts. -/
noncomputable section
namespace TriangleMoments.FixedGrid
open MeasureTheory

/-- At step q, a summable discrepancy below q/4 admits one scale in
[1/2,1] that gives identical codes at every coordinate, including ties. -/
theorem exists_common {ι : Type*} [Countable ι] {X Y : ι → ℝ} {q : ℝ} (hq : 0 < q)
    (hs : Summable (fun i => |X i - Y i|)) (hd : 4*(∑' i, |X i - Y i|) < q) :
    ∃ t ∈ Set.Icc (1/2:ℝ) 1, ∀ i, rnd (t*X i/q) = rnd (t*Y i/q) := by
  let B (i : ι) := bad (X i/q) (Y i/q)
  let U := ⋃ i, B i
  have hA : volume U ≤ ENNReal.ofReal (2/q * ∑' i, |X i - Y i|) := by
    apply (measure_iUnion_le B).trans
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (hs.mul_left _)]
    apply tsum_le_tsum
    intro i
    apply (volume_bound _ _).trans_eq
    rw [← sub_div, abs_div, abs_of_pos hq]
    congr 1
    ring
  have hU : volume U < volume (Set.Icc (1/2:ℝ) 1) := by
    apply hA.trans_lt
    rw [Real.volume_Icc, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      div_mul_eq_mul_div, div_lt_iff₀ hq]
    linarith
  have ex : ¬ Set.Icc (1/2:ℝ) 1 ⊆ U := fun hs' => hU.not_ge (measure_mono hs')
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp ex
  refine ⟨t, ht, fun i => ?_⟩
  rw [mul_div_assoc, mul_div_assoc]
  by_contra hne
  exact hn (Set.mem_iUnion.mpr ⟨i, show t ∈ B i from ⟨ht, hne⟩⟩)

/-- Each coordinate can use its own prescribed step. Measuring
the differences in local grid units leaves one common rescaling. -/
theorem common_steps {ι : Type*} [Countable ι] {X Y q : ι → ℝ}
    (hs : Summable (fun i => |X i / q i - Y i / q i|))
    (hd : 4*(∑' i, |X i / q i - Y i / q i|) < 1) :
    ∃ t ∈ Set.Icc (1/2:ℝ) 1, ∀ i, rnd (t*X i/q i) = rnd (t*Y i/q i) := by
  obtain ⟨t, ht, he⟩ := exists_common (X:=fun i => X i / q i)
    (Y:=fun i => Y i / q i) zero_lt_one hs hd
  exact ⟨t, ht, fun i => by simpa only [div_one, mul_div_assoc] using he i⟩

end TriangleMoments.FixedGrid
end
