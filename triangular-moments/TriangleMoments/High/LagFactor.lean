import TriangleMoments.High.LagDecode

/-!
A real rank-one stability inequality. The entrywise absolute sum of the
outer-product difference controls the product of the two possible signal
distances. The factor 2 is sharp already in dimension two.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments

/-- Unnormalised absolute sum on the observed sample indices. -/
def l1 (N : ℕ) (a : Signal) : ℝ := ∑ i ∈ Icc 1 N, |a i|

/-- Entrywise absolute sum of the difference of two outer products. -/
def outerDist (N : ℕ) (a d : Signal) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, |a i*a j - d i*d j|

private def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma orient_cases (x : ℝ) : orient x = 1 ∨ orient x = -1 := by
  unfold orient
  split <;> simp

private lemma abs_orient (x : ℝ) : |orient x| = 1 := by
  rcases orient_cases x with h|h <;> rw [h] <;> norm_num

private lemma orient_mul (x : ℝ) : orient x*x = |x| := by
  unfold orient
  split
  · next h => rw [abs_of_nonneg h, one_mul]
  · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]

/-- One bounded quadratic form attains this separation. -/
theorem outerDist_witness (N : ℕ) (a d : Signal) :
    ∃ f : ℕ → ℕ → ℝ, (∀ i j, |f i j| = 1) ∧
      quadratic N f a - quadratic N f d = outerDist N a d := by
  refine ⟨fun i j => orient (a i*a j - d i*d j), fun _ _ => abs_orient _, ?_⟩
  rw [quadratic, quadratic, outerDist, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_sub, orient_mul]

theorem quadratic_distance {f : ℕ → ℕ → ℝ} (hf : ∀ i j, |f i j| ≤ 1)
    (N : ℕ) (a d : Signal) :
    |quadratic N f a - quadratic N f d| ≤ outerDist N a d := by
  rw [quadratic, quadratic, outerDist, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf i j)

private def project (N : ℕ) (p a : Signal) : ℝ := ∑ i ∈ Icc 1 N, p i * a i

private lemma aligned_sub (N : ℕ) (a d : Signal) :
    project N (fun i => orient (a i-d i)) a -
      project N (fun i => orient (a i-d i)) d = l1 N (a-d) := by
  rw [project, project, l1, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, ← mul_sub, orient_mul]

private lemma aligned_add (N : ℕ) (a d : Signal) :
    project N (fun i => orient (a i+d i)) a +
      project N (fun i => orient (a i+d i)) d = l1 N (a+d) := by
  rw [project, project, l1, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.add_apply, ← mul_add, orient_mul]

private lemma project_sub_le (N : ℕ) (a d p : Signal) (hp : ∀ i, |p i| = 1) :
    |project N p a - project N p d| ≤ l1 N (a-d) := by
  rw [project, project, l1, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, ← mul_sub, abs_mul, hp, one_mul]

/-- Two choices of signs in the mixed quadratic form are obtained by
swapping p and q. Both tests are bounded entrywise by one. -/
private def test (p q : Signal) (i j : ℕ) :=
  (p i*q j + q i*p j + p i*p j - q i*q j)/2

private lemma test_bound {p q : Signal} (hp : ∀ i, p i = 1 ∨ p i = -1)
    (hq : ∀ i, q i = 1 ∨ q i = -1) (i j : ℕ) : |test p q i j| ≤ 1 := by
  unfold test
  rcases hp i with h₁|h₁ <;> rcases hq i with h₂|h₂ <;>
    rcases hp j with h₃|h₃ <;> rcases hq j with h₄|h₄ <;>
    rw [h₁,h₂,h₃,h₄] <;> norm_num

private lemma test_eval (N : ℕ) (p q a : Signal) :
    2*quadratic N (test p q) a =
      2*project N p a*project N q a + (project N p a)^2 - (project N q a)^2 := by
  calc
    _ = project N p a * project N q a + project N q a * project N p a +
        project N p a * project N p a - project N q a * project N q a := by
      simp only [quadratic, project, sum_mul_sum]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold test
      ring
    _ = _ := by ring

private lemma comparison {U V X Y D : ℝ} (hv : 0 ≤ V) (hy : |Y| ≤ U)
    (h₁ : U*V + X*Y + X*U - Y*V ≤ 2*D)
    (h₂ : U*V + X*Y - X*U + Y*V ≤ 2*D) :
    U*V ≤ 2*D := by
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  rcases le_total 0 X with hx|hx <;> rcases le_total 0 Y with ht|ht
  · linarith only [h₁,h₂,mul_nonneg hx ht]
  · linarith only [h₁,mul_nonneg hx (show 0 ≤ Y+U by linarith),mul_nonpos_of_nonpos_of_nonneg ht hv]
  · linarith only [h₂,mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr hy₂),mul_nonneg ht hv]
  · linarith only [h₁,h₂,mul_nonneg_of_nonpos_of_nonpos hx ht]

/-- A sign-invariant stability estimate with no nonvanishing assumption. -/
theorem product_le_outerDist (N : ℕ) (a d : Signal) :
    l1 N (a-d)*l1 N (a+d) ≤ 2*outerDist N a d := by
  let p (i : ℕ) := orient (a i-d i)
  let q (i : ℕ) := orient (a i+d i)
  have hp (i : ℕ) : p i = 1 ∨ p i = -1 := orient_cases _
  have hq (i : ℕ) : q i = 1 ∨ q i = -1 := orient_cases _
  have h₁ := le_trans (le_abs_self _) (quadratic_distance (test_bound hp hq) N a d)
  have h₂ := le_trans (le_abs_self _) (quadratic_distance (test_bound hq hp) N a d)
  have hU : project N p a - project N p d = l1 N (a-d) := aligned_sub N a d
  have hV : project N q a + project N q d = l1 N (a+d) := aligned_add N a d
  apply comparison (X:=project N p a + project N p d)
    (by unfold l1; exact sum_nonneg fun _ _ => abs_nonneg _)
    (project_sub_le N a d q (fun _ => abs_orient _))
  · rw [← hU, ← hV]
    linarith only [h₁,test_eval N p q a,test_eval N p q d]
  · rw [← hU, ← hV]
    linarith only [h₂,test_eval N q p a,test_eval N q p d]

theorem sign_distance_sq (N : ℕ) (a d : Signal) :
    (min (l1 N (a-d)) (l1 N (a+d)))^2 ≤ 2*outerDist N a d := by
  apply le_trans _ (product_le_outerDist N a d)
  have hu : 0 ≤ l1 N (a-d) := sum_nonneg fun _ _ => abs_nonneg _
  have hv : 0 ≤ l1 N (a+d) := sum_nonneg fun _ _ => abs_nonneg _
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hu hv) hu

/-- The two distinct coordinate vectors attain equality with positive separation. -/
theorem product_sharp :
    ∃ a d : Signal, 0 < outerDist 2 a d ∧
      l1 2 (a-d)*l1 2 (a+d) = 2*outerDist 2 a d := by
  refine ⟨fun i => if i=1 then 1 else 0, fun i => if i=2 then 1 else 0, ?_⟩
  have h : Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  norm_num [outerDist,l1,h]

/-- A linear estimate when at least one signal is bounded away from zero. -/
theorem signal_scale_bound (N : ℕ) (a d : Signal) :
    min (l1 N (a-d)) (l1 N (a+d)) * max (l1 N a) (l1 N d) ≤ 2*outerDist N a d := by
  have ha : 2*l1 N a ≤ l1 N (a-d)+l1 N (a+d) := by
    rw [l1, l1, l1, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply,Pi.add_apply]
    have h := abs_add_le (a i-d i) (a i+d i)
    rwa [show a i-d i+(a i+d i) = 2*a i by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hd : 2*l1 N d ≤ l1 N (a-d)+l1 N (a+d) := by
    rw [l1, l1, l1, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply,Pi.add_apply]
    have h := abs_sub (a i-d i) (a i+d i)
    rwa [show a i-d i-(a i+d i) = -(2*d i) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hh : max (l1 N a) (l1 N d) ≤ max (l1 N (a-d)) (l1 N (a+d)) := by
    have h₁ := le_max_left (l1 N (a-d)) (l1 N (a+d))
    have h₂ := le_max_right (l1 N (a-d)) (l1 N (a+d))
    exact max_le (by linarith) (by linarith)
  have hm : 0 ≤ min (l1 N (a-d)) (l1 N (a+d)) :=
    le_min (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hh hm).trans ?_
  rw [min_mul_max]
  exact product_le_outerDist N a d

end TriangleMoments.LagInterpolation
end
