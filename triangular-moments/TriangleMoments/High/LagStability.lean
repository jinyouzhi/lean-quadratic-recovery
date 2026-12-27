import TriangleMoments.High.LagUpper
import TriangleMoments.High.LagFactor

/-!
Stability from the finite triangle of autocorrelation moments. The input may
have arbitrary entry sizes. A uniform perturbation bound suffices, and equal
rounded codes give such a bound at the prescribed grid step.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments FixedGrid
variable {N : ℕ} {δ q : ℝ} {a d : Signal}

/-- Two real arrays need only be close at the finite set of queried coordinates. -/
theorem finite_decode_error (hδ : 0 ≤ δ) {X Y : Kernel}
    (h : ∀ s k, s+k < N → |X s k - Y s k| ≤ δ)
    {f : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, |f i j| ≤ B) :
    |decode N f X - decode N f Y| ≤ 2*Real.sqrt ((N:ℝ)/3)*δ*B*2^(3*N) := by
  let Z : Kernel := fun s k => if s+k < N then X s k else Y s k
  have hz : decode N f X = decode N f Z :=
    decode_congr f (fun _ _ hk => (ite_eq_left hk).symm)
  have hzy (s k : ℕ) (_ : k < N) : |Z s k - Y s k| ≤ 2*δ/2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    unfold Z
    split
    · exact h s k (by assumption)
    · simpa using hδ
  rw [hz]
  apply (decode_error (by positivity : 0 ≤ 2*δ) hf hzy).trans
  apply (mul_le_mul_of_nonneg_left (total_cost N) (by positivity)).trans
  calc
    _ ≤ (N:ℝ)*(2*δ)*B*(N.centralBinom*2^N) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)) (by positivity)
    _ = (N:ℝ)*N.centralBinom*(2*δ*B*2^N) := by ring
    _ ≤ Real.sqrt ((N:ℝ)/3)*4^N*(2*δ*B*2^N) :=
      mul_le_mul_of_nonneg_right (central_scaled N) (by positivity)
    _ = _ := by
      rw [pow_mul, show (2:ℝ)^3=4*2 by norm_num, mul_pow (4:ℝ) 2]
      ring

/-- The entire outer product is stable in entrywise ℓ¹, without a factor
for the number of matrix entries. Choose one weight matrix after fixing
the two signals. -/
theorem outerDist_of_close (hδ : 0 ≤ δ)
    (h : ∀ s k, s+k < N → |data N a s k - data N d s k| ≤ δ) :
    outerDist N a d ≤ 2*Real.sqrt ((N:ℝ)/3)*δ*2^(3*N) := by
  obtain ⟨f,hf,he⟩ := outerDist_witness N a d
  have ht := finite_decode_error hδ h zero_le_one (f:=f) (fun i _ j _ => (hf i j).le)
  rw [decode_exact, decode_exact, he, mul_one] at ht
  exact (le_abs_self _).trans ht

theorem product_of_close (hδ : 0 ≤ δ)
    (h : ∀ s k, s+k < N → |data N a s k - data N d s k| ≤ δ) :
    l1 N (a-d)*l1 N (a+d) ≤ 4*Real.sqrt ((N:ℝ)/3)*δ*2^(3*N) := by
  exact (product_le_outerDist N a d).trans
    ((mul_le_mul_of_nonneg_left (outerDist_of_close hδ h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

/-- Two numbers in one rounding cell have distance strictly less than one step. -/
private lemma cell_distance {x y : ℝ} (hq : 0 < q)
    (he : rnd (x/q) = rnd (y/q)) : |x-y| < q := by
  rw [← div_lt_one hq, ← abs_of_pos hq, ← abs_div, sub_div, abs_lt]
  unfold rnd at he
  have h₁ := Int.floor_le (x/q+1/2)
  have h₂ := Int.lt_floor_add_one (x/q+1/2)
  rw [he] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,Int.floor_le (y/q+1/2), Int.lt_floor_add_one (y/q+1/2)]

/-- A code collision on the queried entries suffices, with no condition on
the remaining orders. -/
theorem close_of_equal (hq : 0 < q)
    (h : ∀ s k, s+k < N → record N q a s k = record N q d s k) :
    ∀ s k, s+k < N → |data N a s k - data N d s k| ≤ q :=
  fun s k hk => (cell_distance hq (h s k hk)).le

theorem outerDist_of_equal (hq : 0 < q)
    (h : ∀ s k, s+k < N → record N q a s k = record N q d s k) :
    outerDist N a d ≤ 2*Real.sqrt ((N:ℝ)/3)*q*2^(3*N) :=
  outerDist_of_close hq.le (close_of_equal hq h)

theorem product_of_equal (hq : 0 < q)
    (h : ∀ s k, s+k < N → record N q a s k = record N q d s k) :
    l1 N (a-d)*l1 N (a+d) ≤ 4*Real.sqrt ((N:ℝ)/3)*q*2^(3*N) :=
  product_of_close hq.le (close_of_equal hq h)

/-- Uniform recovery of the signal up to its global sign. -/
theorem signal_of_equal (hq : 0 < q)
    (h : ∀ s k, s+k < N → record N q a s k = record N q d s k) :
    min (l1 N (a-d)) (l1 N (a+d)) ≤ Real.sqrt (4*Real.sqrt ((N:ℝ)/3)*q*2^(3*N)) := by
  apply Real.le_sqrt_of_sq_le
  exact (sign_distance_sq N a d).trans
    ((mul_le_mul_of_nonneg_left (outerDist_of_equal hq h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

/-- Away from zero the sign-invariant error is linear in the grid step. -/
theorem signal_linear_of_equal (hq : 0 < q)
    (h : ∀ s k, s+k < N → record N q a s k = record N q d s k)
    (hp : 0 < max (l1 N a) (l1 N d)) :
    min (l1 N (a-d)) (l1 N (a+d)) ≤
      4*Real.sqrt ((N:ℝ)/3)*q*2^(3*N) / max (l1 N a) (l1 N d) := by
  rw [le_div_iff₀ hp]
  exact (signal_scale_bound N a d).trans
    ((mul_le_mul_of_nonneg_left (outerDist_of_equal hq h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

end TriangleMoments.LagInterpolation
end
