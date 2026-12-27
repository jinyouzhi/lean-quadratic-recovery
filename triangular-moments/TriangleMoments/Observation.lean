import TriangleMoments.Model
import TriangleMoments.Tools.Rescale

namespace TriangleMoments

/-! Dyadic codes of the full moment array and scaling of real signals. -/
noncomputable section
namespace MomentDistance
open Moments Finset
variable {N m : ℕ} {δ : ℝ}

def closeSum (N : ℕ) (X Y : Kernel) (δ : ℝ) : Prop :=
  (∀ k, Summable (fun s => |X s k - Y s k|)) ∧
  (∀ s k, N ≤ k → X s k = Y s k) ∧
  (∑ k ∈ range N, ∑' s, |X s k - Y s k|) ≤ δ

theorem zero_lag_tail (a : Signal) (s k : ℕ) (hk : N ≤ k) : data N a s k = 0 := by
  simp [data,Moments.diag,Nat.sub_eq_zero_of_le hk]


end MomentDistance
namespace FixedGrid
open MeasureTheory Moments MomentDistance Finset
variable {N : ℕ} {X Y : Kernel} {q δ : ℝ}

abbrev Codes := ℕ → ℕ → ℤ
def record (N : ℕ) (q : ℝ) (a : Signal) : Codes := fun s k => rnd (data N a s k/q)

theorem avoid (h : closeSum N X Y δ) (hq : 0 < q) (hδ : 4*δ < q) :
    ∃ t ∈ Set.Icc (1/2:ℝ) 1, ∀ s k, rnd (t*X s k/q) = rnd (t*Y s k/q) := by
  let X' : ℕ × ℕ → ℝ := fun p => X p.2 p.1
  let Y' : ℕ × ℕ → ℝ := fun p => Y p.2 p.1
  let d : ℕ × ℕ → ℝ := fun p => |X' p - Y' p|
  have hz (k : ℕ) (hk : k ∉ range N) : (∑' s, d (k,s)) = 0 := by
    have hh : N ≤ k := le_of_not_gt (mt mem_range.mpr hk)
    have he : ∀ s, X s k = Y s k := fun s => h.2.1 s k hh
    simp [d, X', Y', he]
  have hs : Summable d :=
    (summable_prod_of_nonneg (show 0 ≤ d from fun _ => abs_nonneg _)).mpr
      ⟨fun k => h.1 k, summable_of_ne_finset_zero hz⟩
  have hu : (∑' p, d p) ≤ δ := by
    rw [hs.tsum_prod, tsum_eq_sum hz]
    exact h.2.2
  obtain ⟨t, ht, he⟩ := exists_common (X:=X') (Y:=Y') hq hs
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by norm_num)) hδ)
  exact ⟨t, ht, fun s k => he (k,s)⟩

def scale (r : ℝ) (a : Signal) : Signal := fun i => r*a i

theorem scale_ok {a : Signal} (ha : Model.Admissible N a)
    {r : ℝ} (hr : |r| ≤ 1) : Model.Admissible N (scale r a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [scale,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (ha.1 i hi)
  · simp only [scale,← mul_sum,ha.2.1,mul_zero]
  · intro d j l v hd hd' hj hl hv hv' J
    simp only [scale,← mul_sum,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans
      (ha.2.2.1 d j l v hd hd' hj hl hv hv')
  · intro h hh
    apply le_trans _ (ha.2.2.2 h hh)
    apply sum_le_sum
    intro x _
    rw [Windows.tile_D,Windows.tile_D]
    simp only [Windows.D,scale,← mul_sum]
    rw [sq_le_sq,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr

theorem scale_data (N : ℕ) (a : Signal) (r : ℝ) (s k : ℕ) :
    data N (scale r a) s k = r^2 * data N a s k := by
  rw [data,data,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by unfold scale; ring

theorem scale_tri (N : ℕ) (a : Signal) (r : ℝ) :
    triangular N (scale r a) = r^2 * triangular N a := by
  simp only [triangular,scale,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end FixedGrid
end

end TriangleMoments
