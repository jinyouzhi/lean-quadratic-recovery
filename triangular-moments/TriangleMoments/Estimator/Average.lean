import TriangleMoments.Estimator.Kernel
import TriangleMoments.Estimator.Cut
import TriangleMoments.Tools.Convolution

namespace TriangleMoments

/-! Represent the weighted sum as an average of translated triangles. -/
noncomputable section
namespace Approximation
open Windows Finset MeasureTheory CutKernel Polynomial
open scoped Classical
variable {N n : ℕ}

def sample (N : ℕ) (u : ℝ) : ℕ := ⌊(N:ℝ)*(1+u)⌋₊

theorem sample_bounds (N : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    sample N u ≤ 2*N ∧ (Nat.dist (sample N u) N:ℝ) ≤ 1+N*|u| := by
  have hh : 0 ≤ (N:ℝ)*(1+u) := mul_nonneg (by positivity) (by linarith [hu.1])
  have hlo : (sample N u:ℝ) ≤ N*(1+u) := Nat.floor_le hh
  have hup : (N:ℝ)*(1+u) < (sample N u:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · have ht : (sample N u:ℝ) ≤ 2*N := by
      linarith only [hlo,mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast ht
  · rcases le_total (sample N u) N with he|he
    · rw [Nat.dist_eq_sub_of_le he,Nat.cast_sub he]
      linarith only [hup,mul_le_mul_of_nonneg_left (neg_le_abs u) (Nat.cast_nonneg (α:=ℝ) N)]
    · rw [Nat.dist_eq_sub_of_le_right he,Nat.cast_sub he]
      linarith only [hlo,mul_le_mul_of_nonneg_left (le_abs_self u) (Nat.cast_nonneg (α:=ℝ) N)]

theorem S_as_sum (a : Windows.Seq) (N t : ℕ) :
    S a N t = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if i+j ≤ t then a i * a j else 0 := by
  symm
  apply Eq.trans (b:=∑ i ∈ Icc 1 N, a i * ∑ j ∈ Icc 1 (min N (t-i)), a j)
  · apply sum_congr rfl
    intro i _
    rw [← sum_filter,Finset.mul_sum]
    congr 1
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  intro i hi hn
  simp only [mem_Icc] at hi hn
  rw [Nat.sub_eq_zero_of_le (by omega : t ≤ i),min_eq_right (by omega),Icc_eq_empty_of_lt
    (by decide : (0:ℕ) < 1),sum_empty,mul_zero]

def theta (N i j : ℕ) : ℝ := 2*(((i:ℝ)+j)/(2*N))-1

theorem active (hN : 3 ≤ N) {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) (i j : ℕ) :
    i+j ≤ sample N u ↔ u ∈ Set.Ici (theta N i j) := by
  rw [sample,Nat.le_floor_iff (mul_nonneg (by positivity) (by linarith [hu.1])),
    Nat.cast_add, Set.mem_Ici,theta]
  have hn : 0 < (N:ℝ) := by positivity
  rw [show 2*(((i:ℝ)+j)/(2*N)) = (i+j:ℝ)/N by field_simp,sub_le_iff_le_add,div_le_iff₀ hn]
  constructor <;> intro h <;> linarith

def part (a : Windows.Seq) (N n i j : ℕ) : ℝ → ℝ :=
  (Set.Ici (theta N i j)).indicator (fun u => density n u * (a i*a j))

theorem part_int (a : Windows.Seq) (N n i j : ℕ) :
    IntegrableOn (part a N n i j) (Set.Icc (-1:ℝ) 1) volume := by
  have hd : Continuous (density n) := (K_continuous n).div_const _
  exact ((hd.mul continuous_const).integrableOn_Icc).indicator measurableSet_Ici

theorem part_sum (a : Windows.Seq) (hN : 3 ≤ N) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    density n u * S a N (sample N u) = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, part a N n i j u := by
  simp only [S_as_sum,Finset.mul_sum,mul_ite,mul_zero,active hN hu,part,Set.indicator]

theorem part_eval (a : Windows.Seq) (hN : 3 ≤ N) (n : ℕ)
    {i j : ℕ} (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) :
    (∫ u in Set.Icc (-1:ℝ) 1, part a N n i j u) =
      (cut n).eval (((i:ℝ)+j)/(2*N)) * (a i*a j) := by
  have h0 : -1 ≤ theta N i j := by unfold theta; linarith [show (0:ℝ) ≤ ((i:ℝ)+j)/(2*N) by positivity]
  have h1 : theta N i j ≤ 1 := by
    have he : ((i:ℝ)+j)/(2*N) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hx := (mem_Icc.mp hi).2
      have hy := (mem_Icc.mp hj).2
      exact_mod_cast (show i+j ≤ 2*N by omega)
    unfold theta
    linarith
  have h : Set.Icc (-1:ℝ) 1 ∩ Set.Ici (theta N i j) = Set.Icc (theta N i j) 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h0.trans h.1,h.2⟩,h.1⟩⟩
  rw [part,setIntegral_indicator measurableSet_Ici,h,integral_mul_const,eval_cut]
  unfold theta at h1 ⊢
  rw [
    intervalIntegral.integral_of_le h1,integral_Icc_eq_integral_Ioc]

theorem average (a : Windows.Seq) (hN : 3 ≤ N) (n : ℕ) :
    IntervalIntegrable (fun u => density n u * S a N (sample N u)) volume (-1) 1 ∧
    (∫ u in (-1:ℝ)..1, density n u * S a N (sample N u)) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (cut n).eval (((i:ℝ)+j)/(2*N)) * (a i*a j) := by
  let V := Set.Icc (-1:ℝ) 1
  have hV : MeasurableSet V := measurableSet_Icc
  have hsub : (fun u => density n u * S a N (sample N u)) =ᵐ[volume.restrict V]
      (fun u => ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, part a N n i j u) :=
    (ae_restrict_iff' hV).mpr (Filter.Eventually.of_forall fun _ hu => part_sum a hN n hu)
  have hs (i : ℕ) : Integrable (fun u => ∑ j ∈ Icc 1 N, part a N n i j u)
      (volume.restrict V) := integrable_finsetSum _ fun j _ => part_int a N n i j
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),← integral_Icc_eq_integral_Ioc]
  refine ⟨(integrable_finsetSum (Icc 1 N) fun i _ => hs i).congr hsub.symm,?_⟩
  rw [integral_congr_ae hsub,integral_finsetSum _ (fun i _ => hs i)]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => part_int a N n i j)]
  exact sum_congr rfl fun _ hj => part_eval a hN n hi hj

end Approximation
end

end TriangleMoments
