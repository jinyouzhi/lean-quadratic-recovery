import TriangleMoments.Tools.Windows

namespace TriangleMoments

/-!
For the short-window modulus, all functions vanish at the origin.
A natural subtraction in a shift implements extension by zero on negative
indices, so endpoints of the support require no separate estimates.
-/
noncomputable section
namespace Windows
open Finset
variable {a : Windows.Seq} {N : ℕ}

private def preSum (a : Windows.Seq) (N x : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N x), a i

private lemma preSum_diff (a : Windows.Seq) (N x h : ℕ) :
    preSum a N x - preSum a N (x-h) = Windows.D a N h x := by
  by_cases hx : x-h ≤ N
  · have he : Icc 1 (min N x) = Icc 1 (x-h) ∪ Ioc (x-h) (min x N) := by
      ext i
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) (min x N)) := by
      rw [disjoint_left]
      intro i hi hj
      exact not_lt_of_ge (mem_Icc.mp hi).2 (mem_Ioc.mp hj).1
    rw [preSum, preSum, Windows.D, min_eq_right hx, he, sum_union hd]
    ring
  · rw [preSum, preSum, Windows.D, min_eq_left (show N ≤ x by omega),
      min_eq_left (show N ≤ x-h by omega), sub_self, Ioc_eq_empty_of_le (by omega), sum_empty]

private lemma full (a : Windows.Seq) (N t : ℕ) :
    Windows.S a N t = ∑ i ∈ Icc 1 N, a i * preSum a N (t-i) := by
  refine sum_subset (fun i hi => ?_) (fun i hi hnot => ?_)
  · have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  · have := mem_Icc.mp hi
    rw [mem_Icc] at hnot
    rw [show t-i = 0 by omega]
    simp

private lemma diff (a : Windows.Seq) (N t h : ℕ) :
    Windows.S a N t - Windows.S a N (t-h) = ∑ i ∈ Icc 1 N, a i * Windows.D a N h (t-i) := by
  rw [full, full, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, show t-h-i = t-i-h by omega, preSum_diff]

private lemma expand (a : Windows.Seq) (N d x : ℕ) :
    Windows.D a N d x = ∑ i ∈ Icc 1 N, if x-d < i ∧ i ≤ x then a i else 0 := by
  rw [← sum_filter, Windows.D]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc, mem_Ioc]
  omega

private lemma slide (a : Windows.Seq) (N d h t : ℕ) {i : ℕ} (hi : i ∈ Icc 1 N) :
    (∑ x ∈ Icc 1 (N+d),
      (if x-d < i ∧ i ≤ x then a i else 0) * Windows.D a N h (t-x)) =
    ∑ j ∈ range d, a i * Windows.D a N h (t-j-i) := by
  have h := mem_Icc.mp hi
  simp only [ite_mul, zero_mul, ← sum_filter]
  apply sum_nbij' (fun x => x-i) (fun j => i+j)
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter, mem_Icc]
    omega
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    omega
  · intro j _
    omega
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    rw [show t-(x-i)-i = t-x by omega]

/-- Backwards average of the triangular statistic over d cuts. -/
def smooth (a : Windows.Seq) (N d t : ℕ) : ℝ :=
  (∑ j ∈ range d, Windows.S a N (t-j)) / d

/-- Exact identity for differences of two smoothed triangular sums. -/
theorem convolution (a : Windows.Seq) (N d h t : ℕ) :
    smooth a N d t - smooth a N d (t-h) =
      (∑ x ∈ Icc 1 (N+d), Windows.D a N d x * Windows.D a N h (t-x)) / d := by
  rw [smooth, smooth, ← sub_div, ← sum_sub_distrib]
  congr 1
  simp_rw [expand a N d, sum_mul]
  rw [sum_comm (s:=Icc 1 (N+d))]
  have he : (∑ i ∈ Icc 1 N, ∑ x ∈ Icc 1 (N+d),
      (if x-d < i ∧ i ≤ x then a i else 0) * Windows.D a N h (t-x)) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ range d, a i * Windows.D a N h (t-j-i) :=
    sum_congr rfl fun _ hi => slide a N d h t hi
  rw [he, sum_comm (s:=Icc 1 N)]
  refine sum_congr rfl fun j _ => ?_
  rw [show t-h-j = t-j-h by omega, diff]

def cap (N : ℕ) := 512*(N:ℝ)*(Real.log (2*N))^2

private lemma cap_nonneg (N : ℕ) : 0 ≤ cap N := by unfold cap; positivity

private lemma energy (ha : LogEnergy N a) {h : ℕ} (hh : 1 ≤ h) (hu : h ≤ N) :
    (∑ x ∈ Icc 1 (N+h), (Windows.D a N h x)^2) ≤ h*cap N/2 := by
  have he := ha h (mem_Icc.mpr ⟨hh,hu⟩)
  simp only [Windows.tile_D] at he
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu' : (h:ℝ) ≤ N := by exact_mod_cast hu
  have hp : (0:ℝ) < h := by linarith
  have hlo : 1 ≤ 2*(N:ℝ)/h := by rw [le_div_iff₀ hp]; linarith
  have hhi : 2*(N:ℝ)/h ≤ 2*N := div_le_self (by positivity) hh'
  have hs := Real.log_le_log (zero_lt_one.trans_le hlo) hhi
  have hq := Real.log_nonneg hlo
  apply he.trans
  calc
    _ ≤ 256*(h:ℝ)*N*Real.log (2*N)^2 := by gcongr
    _ = _ := by unfold cap; ring

variable {C : ℝ}

private lemma energy_shift (a : Windows.Seq) (N d h t : ℕ) :
    (∑ x ∈ Icc 1 (N+d), (Windows.D a N h (t-x))^2) ≤
    ∑ y ∈ Icc 1 (N+h), (Windows.D a N h y)^2 := by
  let B := (Icc 1 (N+d)).filter fun x => t-x ∈ Icc 1 (N+h)
  have hs : (B.image (fun x => t-x)) ⊆ Icc 1 (N+h) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hinj : Set.InjOn (fun x => t-x) ↑B := by
    intro x hx y hy he
    have hu := mem_Icc.mp (mem_filter.mp hx).2
    have hv := mem_Icc.mp (mem_filter.mp hy).2
    dsimp only at he
    omega
  calc
    _ = ∑ x ∈ B, (Windows.D a N h (t-x))^2 := by
      symm
      refine sum_filter_of_ne fun x _ hx => ?_
      by_contra hc
      rw [mem_Icc] at hc
      have hle : min (t-x) N ≤ t-x-h := by omega
      rw [Windows.D, Ioc_eq_empty_of_le hle, sum_empty, zero_pow (by decide : 2 ≠ 0)] at hx
      exact hx rfl
    _ = ∑ y ∈ B.image (fun x => t-x), (Windows.D a N h y)^2 :=
      (sum_image (f := fun y => (Windows.D a N h y)^2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

private lemma product_bound (x y : ℝ) : |x*y| ≤ (x^2 + y^2)/2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem smooth_shift (ha : EnergyControl N a C) {d h : ℕ}
    (hd : 1 ≤ d) (hdu : d ≤ N) (hh : 1 ≤ h) (hu : h ≤ N)
    (hu' : h ≤ 2*d) (t : ℕ) :
    |smooth a N d t - smooth a N d (t-h)| ≤ C := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [convolution, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ x ∈ Icc 1 (N+d), |Windows.D a N d x * Windows.D a N h (t-x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Icc 1 (N+d), ((Windows.D a N d x)^2 + (Windows.D a N h (t-x))^2)/2 :=
      sum_le_sum fun _ _ => product_bound _ _
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      have h₁ := ha.bound hd hdu
      have h₂ := (energy_shift a N d h t).trans (ha.bound hh hu)
      have h₃ := mul_le_mul_of_nonneg_right
        (show (h:ℝ) ≤ 2*d by exact_mod_cast hu') (ha.nonneg)
      have h₄ := mul_nonneg hp.le (ha.nonneg)
      linarith only [h₁,h₂,h₃,h₄]

private lemma twice (a : Windows.Seq) (N d t : ℕ) (hd : 1 ≤ d) :
    2 * smooth a N (2*d) t = smooth a N d t + smooth a N d (t-d) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [smooth, smooth, smooth, two_mul d, sum_range_add, Nat.cast_add]
  simp_rw [Nat.sub_add_eq]
  field_simp
  ring

private lemma up (ha : EnergyControl N a C) {d : ℕ}
    (hd : 1 ≤ d) (hu : d ≤ N) (t : ℕ) :
    |smooth a N d t - smooth a N (2*d) t| ≤ C := by
  have he := twice a N d t hd
  have h := abs_le.mp (smooth_shift ha hd hu hd hu (by omega) t)
  rw [abs_le]
  constructor <;> linarith only [h, he, ha.nonneg]

private lemma telescope (ha : EnergyControl N a C) (t j : ℕ) (hj : 2^j ≤ N) :
    |Windows.S a N t - smooth a N (2^j) t| ≤ (j:ℝ)*C := by
  induction j with
  | zero => simp [smooth]
  | succ j ih =>
    rw [pow_succ'] at hj ⊢
    have hd : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    have hu : 2^j ≤ N := by omega
    calc
      _ ≤ |Windows.S a N t - smooth a N (2^j) t| +
          |smooth a N (2^j) t - smooth a N (2*2^j) t| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add (ih hu) (up ha hd hu t)).trans_eq (by push_cast; ring)

private lemma close (ha : EnergyControl N a C) {h : ℕ} (hh : 1 ≤ h) (hu : h ≤ N)
    (t : ℕ) :
    |Windows.S a N t - Windows.S a N (t-h)| ≤ (2*(Nat.log 2 h:ℝ)+1)*C := by
  let j := Nat.log 2 h
  have hd : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have dh : 2^j ≤ h := Nat.pow_log_le_self 2 (by omega)
  have hu' : h ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have hdu := dh.trans hu
  calc
    _ ≤ |Windows.S a N t - smooth a N (2^j) t| +
        |smooth a N (2^j) t - Windows.S a N (t-h)| := abs_sub_le _ _ _
    _ ≤ (j:ℝ)*C + (|smooth a N (2^j) t - smooth a N (2^j) (t-h)| +
        |smooth a N (2^j) (t-h) - Windows.S a N (t-h)|) :=
          add_le_add (telescope ha t j hdu) (abs_sub_le _ _ _)
    _ ≤ (j:ℝ)*C + (C + (j:ℝ)*C) := by
      rw [abs_sub_comm (smooth a N (2^j) (t-h))]
      exact add_le_add le_rfl (add_le_add (smooth_shift ha hd hdu hh hu hu' t)
        (telescope ha (t-h) j hdu))
    _ = _ := by unfold j; ring

theorem shift_modulus (ha : EnergyControl N a C) {h : ℕ} (hu : h ≤ N) (t : ℕ) :
    |Windows.S a N t - Windows.S a N (t-h)| ≤
      4*C*(1+Real.log (1+(h:ℝ))) := by
  have hC := ha.nonneg
  by_cases hz : h = 0
  · rw [hz, Nat.sub_zero, sub_self, abs_zero, Nat.cast_zero, add_zero, Real.log_one]
    positivity
  have hh : 1 ≤ h := by omega
  have hh' : (2:ℝ)^(Nat.log 2 h) ≤ h := by exact_mod_cast Nat.pow_log_le_self 2 hz
  have he : (Nat.log 2 h:ℝ)*Real.log 2 ≤ Real.log (1+(h:ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (hh'.trans (by linarith))
  have hc : 2*(Nat.log 2 h:ℝ)+1 ≤ 4*(1+Real.log (1+(h:ℝ))) := by
    linarith only [he, mul_le_mul_of_nonneg_left Windows.lo_log2
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 h))]
  refine (close ha hh hu t).trans ?_
  exact (mul_le_mul_of_nonneg_right hc (ha.nonneg)).trans_eq (by ring)

/-- Uniform control of a triangular sum at distance at most N from the central cut. -/
theorem modulus (ha : EnergyControl N a C)
    (t : ℕ) (ht : t ≤ 2*N) :
    |Windows.S a N t - Windows.S a N N| ≤
      4*C*(1+Real.log (1+(Nat.dist t N:ℝ))) := by
  have hd : Nat.dist t N ≤ N := by
    unfold Nat.dist
    omega
  rcases le_total t N with h|h
  · have he := shift_modulus ha hd N
    rw [show N-Nat.dist t N = t by rw [Nat.dist_eq_sub_of_le h]; omega, abs_sub_comm] at he
    exact he
  · have he := shift_modulus ha hd t
    rw [show t-Nat.dist t N = N by rw [Nat.dist_eq_sub_of_le_right h]; omega] at he
    exact he

/-- A logarithmic window budget implies the uniform energy condition. -/
theorem LogEnergy.control (ha : LogEnergy N a) : EnergyControl N a (cap N) :=
  ⟨cap_nonneg N, energy ha⟩

theorem log_modulus (ha : LogEnergy N a) (t : ℕ) (ht : t ≤ 2*N) :
    |S a N t - S a N N| ≤
      2048*(N:ℝ)*(Real.log (2*N))^2*(1+Real.log (1+(Nat.dist t N:ℝ))) := by
  exact (modulus ha.control t ht).trans_eq (by unfold cap;ring)

end Windows
end

end TriangleMoments
