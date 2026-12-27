import Mathlib

namespace TriangleMoments

/-!
If a lag is maximal among the nonzero diagonals of a rank-two
difference, at most two entries can be nonzero on that diagonal.
Zeroth and any injectively weighted first moment separate them.
-/
noncomputable section
namespace Moments
open Finset

abbrev Signal := ℕ → ℝ
abbrev Kernel := ℕ → ℕ → ℝ
def diag (N k : ℕ) := Icc 1 (N-k)
def diff (a b : Signal) (i j : ℕ) := a i * a j - b i * b j

variable {N k i j l : ℕ} {a b : Signal} {W : Kernel}

private theorem det_zero (a b : Signal) (i j l u v w : ℕ) :
    diff a b i u * diff a b j v * diff a b l w =
      (diff a b i v * diff a b j u) * diff a b l w +
      (diff a b i w * diff a b l u) * diff a b j v +
      (diff a b j w * diff a b l v) * diff a b i u -
      (diff a b i v * diff a b j w * diff a b l u) -
      (diff a b i w * diff a b l v * diff a b j u) := by
  unfold diff
  ring

theorem last_three
    (hz : ∀ u ∈ diag N k, ∀ v ∈ diag N k, u < v → diff a b u (v+k) = 0)
    (hi : i ∈ diag N k) (hj : j ∈ diag N k) (hl : l ∈ diag N k)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    diff a b i (i+k) * diff a b j (j+k) * diff a b l (l+k) = 0 := by
  have swap (u v : ℕ) (hu : u ∈ diag N k) (hv : v ∈ diag N k) (hne : u ≠ v) :
      diff a b u (v+k) * diff a b v (u+k) = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hz u hu v hv h,zero_mul]
    · rw [hz v hv u hu h,mul_zero]
  have cycle (u v w : ℕ) (hu : u ∈ diag N k) (hv : v ∈ diag N k) (hw : w ∈ diag N k)
      (hne : u ≠ v) :
      diff a b u (v+k) * diff a b v (w+k) * diff a b w (u+k) = 0 := by
    by_cases h : u < v
    · rw [hz u hu v hv h,zero_mul,zero_mul]
    by_cases h' : v < w
    · rw [hz v hv w hw h',mul_zero,zero_mul]
    rw [hz w hw u hu (by omega),mul_zero]
  rw [det_zero,swap i j hi hj hij,swap i l hi hl hil,swap j l hj hl hjl,
    cycle i j l hi hj hl hij,cycle i l j hi hl hj hil]
  ring

/-- All upper triangular products are determined by two exact lag sums. -/
theorem products (hw : ∀ k < N, Function.Injective (W k))
    (hz : ∀ k < N, (∑ i ∈ diag N k, diff a b i (i+k)) = 0 ∧
      (∑ i ∈ diag N k, W k i * diff a b i (i+k)) = 0) :
    ∀ k < N, ∀ i ∈ diag N k, diff a b i (i+k) = 0 := by
  classical
  by_contra! bad
  obtain ⟨k₀,hk₀,i₀,hi₀,hn₀⟩ := bad
  let S := (range N).filter fun k => ∃ i ∈ diag N k, diff a b i (i+k) ≠ 0
  have hs : S.Nonempty := ⟨k₀,mem_filter.mpr ⟨mem_range.mpr hk₀,i₀,hi₀,hn₀⟩⟩
  let k := S.max' hs
  obtain ⟨hk',i,hi,hni⟩ := mem_filter.mp (S.max'_mem hs)
  have hk : k < N := mem_range.mp hk'
  have hmax : ∀ u ∈ diag N k, ∀ v ∈ diag N k, u < v → diff a b u (v+k) = 0 := by
    intro u hu v hv huv
    have hu' := mem_Icc.mp hu
    have hv' := mem_Icc.mp hv
    by_contra hn
    have hm : v+k-u ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),u,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [show u+(v+k-u) = v+k by omega]
    exact (not_le.mpr (show k < v+k-u by omega)) (le_max' S _ hm)
  obtain ⟨h₀,h₁⟩ := hz k hk
  by_cases many : ∃ j ∈ diag N k, j ≠ i ∧ diff a b j (j+k) ≠ 0
  · obtain ⟨j,hj,hji,hnj⟩ := many
    have eq : (∑ l ∈ diag N k, (W k l - W k j) * diff a b l (l+k)) = 0 := by
      simp_rw [sub_mul,sum_sub_distrib,← mul_sum,h₀,h₁,mul_zero,sub_zero]
    have ht : ∀ l ∈ diag N k, l ≠ i → (W k l - W k j) * diff a b l (l+k) = 0 := by
      intro l hl hli
      by_cases h : l = j
      · rw [h,sub_self,zero_mul]
      have hp := last_three hmax hi hj hl (Ne.symm hji) (Ne.symm hli) (Ne.symm h)
      rw [(mul_eq_zero.mp hp).resolve_left (mul_ne_zero hni hnj),mul_zero]
    rw [sum_eq_single_of_mem i hi ht] at eq
    exact mul_ne_zero (sub_ne_zero.mpr ((hw k hk).ne (Ne.symm hji))) hni eq
  · rw [sum_eq_single_of_mem i hi (fun j hj hji =>
      Classical.byContradiction fun h => many ⟨j,hj,hji,h⟩)] at h₀
    exact hni h₀

def midpoint (N k i : ℕ) : ℝ := (2*(i:ℝ)+k)/(2*N)

def data (N : ℕ) (a : Signal) (s k : ℕ) : ℝ :=
  (∑ i ∈ diag N k, midpoint N k i ^ s * a i * a (i+k))/(N:ℝ)

def triangular (N : ℕ) (a : Signal) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), a i * a j

theorem all_products
    (he : ∀ s ≤ 1, ∀ k < N, data N a s k = data N b s k) :
    ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, a i*a j = b i*b j := by
  have hw (k : ℕ) (hk : k < N) : Function.Injective (midpoint N k) := by
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    intro r t h
    unfold midpoint at h
    field_simp at h
    exact_mod_cast (show (r:ℝ) = t by linarith)
  have hd (s : ℕ) (hs : s ≤ 1) (k : ℕ) (hk : k < N) :
      (∑ i ∈ diag N k, midpoint N k i ^ s * diff a b i (i+k)) = 0 := by
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have eq := he s hs k hk
    unfold data at eq
    rw [div_left_inj₀ hp.ne'] at eq
    simp_rw [diff,mul_sub,←mul_assoc,sum_sub_distrib,eq,sub_self]
  have hp := products (a:=a) (b:=b) hw (fun k hk => by
    constructor
    · simpa only [pow_zero,one_mul] using hd 0 (by decide) k hk
    · simpa only [pow_one] using hd 1 le_rfl k hk)
  have upper (i j : ℕ) (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) (hle : i ≤ j) :
      a i*a j = b i*b j := by
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have h := hp (j-i) (by omega) i (mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [Nat.add_sub_of_le hle,diff,sub_eq_zero] at h
  intro i hi j hj
  rcases le_total i j with h|h
  · exact upper i j hi hj h
  rw [mul_comm,upper j i hj hi h,mul_comm]

theorem sign_unique (he : ∀ s ≤ 1, ∀ k < N, data N a s k = data N b s k) :
    (∀ i ∈ Icc 1 N, a i = b i) ∨ (∀ i ∈ Icc 1 N, a i = -b i) := by
  have h := all_products he
  by_cases hz : ∃ i ∈ Icc 1 N, a i ≠ 0
  · obtain ⟨i,hi,hne⟩ := hz
    have heq : a i^2 = b i^2 := by simpa only [sq] using h i hi i hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h₁|h₁
    · left
      intro j hj
      apply mul_left_cancel₀ hne
      rw [h i hi j hj,h₁]
    · right
      intro j hj
      apply mul_left_cancel₀ hne
      rw [h i hi j hj,h₁,neg_mul_neg]
  · left
    push Not at hz
    intro i hi
    have heq := h i hi i hi
    rw [hz i hi,zero_mul,eq_comm,mul_eq_zero] at heq
    exact (hz i hi).trans (heq.elim id id).symm

theorem exact_statistic (he : ∀ s ≤ 1, ∀ k < N, data N a s k = data N b s k) :
    triangular N a = triangular N b := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hj' := mem_Icc.mp hj
  exact all_products he i hi j (mem_Icc.mpr ⟨hj'.1,by omega⟩)

end Moments
end

end TriangleMoments
