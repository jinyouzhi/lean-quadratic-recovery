import TriangleMoments.High.LimitScale
import TriangleMoments.High.Scaling
import TriangleMoments.High.CutRule
import TriangleMoments.Rate.Radius

/-! At a fixed signal length, the normalized gaps of admissible signals
exhaust the gaps of balanced signals on the unit grid. The latter need not
be bounded in amplitude, but the gaps are uniformly bounded by interpolation. -/
noncomputable section
namespace TriangleMoments.Risk
open Filter Finset Moments FixedGrid
open scoped Topology

variable {N b : ℕ} {x : ℝ}

/-- Absolute target gaps between balanced signals with identical unit-grid
records. No pointwise, window, or progression bounds are imposed. -/
def unitGaps (N : ℕ) : Set ℝ :=
  {z | ∃ a d : Signal, (∑ i ∈ Icc 1 N, a i) = 0 ∧ (∑ i ∈ Icc 1 N, d i) = 0 ∧
    record N 1 a = record N 1 d ∧ |triangular N a - triangular N d| = z}

/-- Half the worst possible gap on the balanced subspace. -/
def unitRadius (N : ℕ) : ℝ := sSup (unitGaps N) / 2

theorem unitGaps_nonempty (N : ℕ) : (unitGaps N).Nonempty :=
  ⟨0, fun _ => 0, fun _ => 0, by simp, by simp, rfl, by rw [sub_self, abs_zero]⟩

theorem unit_gap_le (hx : x ∈ unitGaps N) :
    x ≤ 2 * ((8:ℝ)^N) := by
  obtain ⟨a,d,_,_,he,rfl⟩ := hx
  let E := LagInterpolation.linearRule N 1 (LagInterpolation.cutFilters N)
  have hE (w : Signal) : |E (record N 1 w) - triangular N w| ≤ (8:ℝ)^N := by
    simpa only [one_mul] using LagInterpolation.cut_rule (N:=N) (by norm_num : (0:ℝ)<1) w
  apply (abs_sub_le _ (E (record N 1 a)) _).trans
  rw [abs_sub_comm (triangular N a), two_mul]
  exact add_le_add (hE a) (by rw [he]; exact hE d)

theorem unitGaps_bounded (N : ℕ) : BddAbove (unitGaps N) :=
  ⟨_, fun _ hx => unit_gap_le hx⟩

theorem unitRadius_upper (N : ℕ) :
    unitRadius N ≤ (8:ℝ)^N := by
  rw [unitRadius, div_le_iff₀ (by norm_num), mul_comm]
  exact csSup_le (unitGaps_nonempty N) fun _ hx => unit_gap_le hx

private theorem up_record (N b : ℕ) (a : Signal) :
    record N 1 (scale (Real.sqrt ((2:ℝ)^b)) a) = record N ((1/2)^b) a := by
  funext s k
  rw [record,record,scale_data,Real.sq_sqrt (by positivity),div_one,div_pow,one_pow]
  congr 1
  field_simp

private theorem down_record (N b : ℕ) (a : Signal) :
    record N ((1/2)^b) (scale (Real.sqrt ((1/2:ℝ)^b)) a) = record N 1 a := by
  funext s k
  rw [record,record,scale_data,Real.sq_sqrt (by positivity),div_one]
  congr 1
  field_simp

/-- Scaling up removes all size restrictions while preserving the codes. -/
theorem grid_gap_mem_unitGaps (hx : x ∈ pairGaps N b) : (2:ℝ)^b * x ∈ unitGaps N := by
  obtain ⟨a,d,ha,hd,he,rfl⟩ := hx
  let r := Real.sqrt ((2:ℝ)^b)
  refine ⟨scale r a,scale r d,?_,?_,?_,?_⟩
  · simp only [scale,←mul_sum,ha.2.1,mul_zero]
  · simp only [scale,←mul_sum,hd.2.1,mul_zero]
  · exact (up_record N b a).trans (he.trans (up_record N b d).symm)
  · rw [scale_tri,scale_tri,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    unfold r
    rw [Real.sq_sqrt (by positivity)]

/-- Any one pair from the balanced subspace gives exactly the same
normalized gap at every sufficiently fine precision. -/
theorem unit_gap_eventually (hN : 3 ≤ N) (hx : x ∈ unitGaps N) :
    ∀ᶠ b : ℕ in atTop, ∃ y ∈ pairGaps N b, (2:ℝ)^b * y = x := by
  obtain ⟨a,d,ha,hd,he,rfl⟩ := hx
  filter_upwards [Model.eventually_admissible hN ha, Model.eventually_admissible hN hd]
    with b ha' hd'
  have he' := (down_record N b a).trans (he.trans (down_record N b d).symm)
  refine ⟨_, ⟨_,_,ha',hd',he',rfl⟩, ?_⟩
  rw [scale_tri,scale_tri,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.sq_sqrt (by positivity),←mul_assoc,←mul_pow]
  norm_num

/-- The union is exact even when the supremum is not attained. -/
theorem unitGaps_eq_union (hN : 3 ≤ N) :
    unitGaps N = ⋃ b : ℕ, (fun y : ℝ => (2:ℝ)^b * y) '' pairGaps N b := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    exact (unit_gap_eventually hN hx).exists
  · rintro ⟨b,y,hy,rfl⟩
    exact grid_gap_mem_unitGaps hy

end TriangleMoments.Risk
end
