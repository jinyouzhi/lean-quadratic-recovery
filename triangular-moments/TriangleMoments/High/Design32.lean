import TriangleMoments.High.Table32
import TriangleMoments.High.TableSound
import TriangleMoments.High.AffineLaw

/-! The 528-entry design changes 81 orders, keeping every lag count.
It beats every affine rule on the standard triangle by a factor of 256. -/
noncomputable section
namespace TriangleMoments.Design32
open Polynomial Finset CutKernel LagInterpolation Moments FixedGrid

def slots (k : ℕ) := (orders (table k)).toFinset

def filters : Filters := fun k => filterRow (table k)

def rule (q : ℝ) := linearRule 32 q filters

theorem counts :
    (∀ k < 32, (slots k).card = 32-k ∧ ∀ s ∈ slots k, s < 64) ∧
    (∑ k ∈ range 32, (slots k).card) = 528 ∧
    (∑ k ∈ range 32, (slots k \ range (32-k)).card) = 81 ∧
    (∑ k ∈ range 32, (range (32-k) \ slots k).card) = 81 := by
  have h (k : ℕ) (hk : k < 32) : (slots k).card = 32-k ∧ ∀ s ∈ slots k, s < 64 := by
    obtain ⟨hl,hn,hs,_⟩ := row_spec (checked k hk)
    exact ⟨(List.toFinset_card_of_nodup hn).trans hl,fun s hu => hs s (List.mem_toFinset.mp hu)⟩
  have he (k : ℕ) (hk : k < 32) : (slots k \ range (32-k)).card = changes k (table k) := by
    let p (s : ℕ) := decide (32 ≤ s+k)
    have he : slots k \ range (32-k) = ((orders (table k)).filter p).toFinset := by
      ext s
      simp only [slots,mem_sdiff,List.mem_toFinset,mem_range,List.mem_filter,p,decide_eq_true_eq]
      exact and_congr_right' (by omega)
    rw [he]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ (row_spec (checked k hk)).2.1)
  have hn : (∑ k ∈ range 32, (slots k \ range (32-k)).card) = 81 := by
    apply (sum_congr rfl fun k hk => he k (mem_range.mp hk)).trans
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    exact total_changes
  refine ⟨h,?_,hn,?_⟩
  · apply (sum_congr rfl fun k hk => (h k (mem_range.mp hk)).1).trans
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    decide +kernel
  · apply Eq.trans _ hn
    exact sum_congr rfl fun k hk =>
      card_sdiff_comm ((card_range _).trans (h k (mem_range.mp hk)).1.symm)

theorem uses_slots {c d : Codes} (q : ℝ) (he : ∀ k < 32, ∀ s ∈ slots k, c s k = d s k) :
    rule q c = rule q d := by
  rw [rule,linearRule,linearRule]
  congr 1
  refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
  dsimp only
  rw [he k (mem_range.mp hk) s (filter_support _ hs)]

theorem exact_reading (a : Signal) :
    (∑ k ∈ range 32, readLag 32 k (filters k) (data 32 a)) = triangular 32 a := by
  rw [← cut_exact]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [read_at_nodes h,read_at_nodes h,cutFilters]
  refine sum_congr rfl fun i hi => ?_
  rw [filters,(row_spec (checked k h)).2.2.2.2 i hi,grid_eval h hi,cutWeight]
  split_ifs <;> norm_num

theorem coefficient_bound :
    (∑ k ∈ range 32, mass (filters k)) ≤ (51666026283748295709:ℝ) := by
  apply (sum_le_sum (s:=range 32) fun k hk =>
    (row_spec (checked k (mem_range.mp hk))).2.2.2.1).trans
  rw [← Nat.cast_sum,← List.toFinset_range,List.sum_toFinset _ List.nodup_range,total_cap]
  exact le_of_eq (by norm_num)

theorem error_bound {q : ℝ} (hq : 0 < q) (a : Signal) :
    |rule q (record 32 q a) - triangular 32 a| ≤ 16*q*51666026283748295709 := by
  rw [← exact_reading]
  apply (linear_record_error hq filters a).trans
  apply (mul_le_mul_of_nonneg_left coefficient_bound (by positivity)).trans
  norm_num
  exact le_of_eq (by ring)

/-- Quantitative comparison with a uniform margin, valid on the whole
real input space for the new rule. Only the competitor is tested on the model. -/
theorem strict_gain {b : ℕ} (hb : 200 ≤ b) (P : Filters) (hp : finiteOrders 32 P) (c : ℝ) :
    ∃ a : Signal, Model.Admissible 32 a ∧ ∀ z : Signal,
      let q := (1/2:ℝ)^b
      256*|rule q (record 32 q z) - triangular 32 z| <
        |linearRule 32 q P (record 32 q a) + c - triangular 32 a| := by
  let q := (1/2:ℝ)^b
  have hq : 0 < q := by unfold q; positivity
  have hs : 8*(32:ℝ)*q*(2*(32:ℝ))^32 ≤ 1 := by
    unfold q
    rw [one_div,inv_pow,show 8*(32:ℝ)=2^8 by norm_num,
      show 2*(32:ℝ)=2^6 by norm_num,← pow_mul,mul_right_comm,← pow_add,
      ← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  have hlt : 65536*Real.sqrt 32*(256*(16*(51666026283748295709:ℝ))) < 8^32 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 8^32)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hit : ∃ a : Signal, Model.Admissible 32 a ∧
      256*(16*q*51666026283748295709) <
        |linearRule 32 q P (record 32 q a) + c - triangular 32 a| := by
    by_contra! hh
    have h := disk_affine_lower le_rfl hq hs hp c hh
    have hu := mul_lt_mul_of_pos_left hlt hq
    simp only [Nat.cast_ofNat] at h
    exact hu.not_ge (h.trans_eq (by ring))
  obtain ⟨a,ha,h⟩ := hit
  exact ⟨a,ha,fun z => (mul_le_mul_of_nonneg_left (error_bound hq z) (by norm_num)).trans_lt h⟩

end TriangleMoments.Design32
end
