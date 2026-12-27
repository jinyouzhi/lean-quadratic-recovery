import Mathlib

namespace TriangleMoments

/- The sign indexed by a subset takes value +1 on the subset and -1
   elsewhere. Using the unnormalized sum gives the mass 2^|s|. -/
namespace Signs
noncomputable section
open Finset
variable {κ : Type*} [DecidableEq κ]

def spin (t : Finset κ) (j : κ) : ℝ := if j ∈ t then 1 else -1

theorem spin_abs (t : Finset κ) (j : κ) : |spin t j| = 1 := by
  unfold spin
  split <;> norm_num

variable {s : Finset κ} {j k : κ}

theorem off_diag (hj : j ∈ s) (hne : k ≠ j) :
    (∑ t ∈ s.powerset, spin t j * spin t k) = 0 := by
  have splitset := sum_powerset_insert (notMem_erase j s)
    (fun t => spin t j * spin t k)
  rw [insert_erase hj, ← sum_add_distrib] at splitset
  refine splitset.trans (sum_eq_zero fun t ht => ?_)
  have hnot : j ∉ t := fun h => notMem_erase j s (mem_powerset.mp ht h)
  by_cases hk : k ∈ t <;> simp [spin,hne,hnot,hk]

theorem cube_trace (s : Finset κ) (H : κ → κ → ℝ) :
    (∑ t ∈ s.powerset, ∑ j ∈ s, ∑ k ∈ s, H j k * spin t j * spin t k) =
    (s.powerset.card:ℝ) * ∑ j ∈ s, H j j := by
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have hz : ∀ k ∈ s, k ≠ j → (∑ t ∈ s.powerset, H j k * spin t j * spin t k) = 0 := by
    intro k _ hne
    simp_rw [mul_assoc,← mul_sum,off_diag hj hne,mul_zero]
  rw [sum_eq_single_of_mem j hj hz]
  have hsame (t : Finset κ) : H j j * spin t j * spin t j = H j j := by
    unfold spin
    split <;> ring
  simp_rw [hsame,sum_const,nsmul_eq_mul]

theorem cube_exp (s : Finset κ) (u : κ → ℝ) :
    (∑ t ∈ s.powerset, Real.exp (∑ j ∈ s, u j * spin t j)) =
      ∏ j ∈ s, (Real.exp (u j) + Real.exp (-(u j))) := by
  rw [Finset.prod_add]
  refine sum_congr rfl fun t ht => ?_
  rw [Real.exp_sum,← prod_sdiff (mem_powerset.mp ht),mul_comm]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp [spin,hj]
  · refine prod_congr rfl fun j hj => ?_
    simp [spin,(mem_sdiff.mp hj).2]

theorem cube_mgf (s : Finset κ) (u : κ → ℝ) :
    (∑ t ∈ s.powerset, Real.exp (∑ j ∈ s, u j * spin t j)) ≤
      (s.powerset.card:ℝ) * Real.exp ((∑ j ∈ s, (u j)^2)/2) := by
  rw [cube_exp]
  calc
    _ ≤ ∏ j ∈ s, (2 * Real.exp ((u j)^2/2)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      have h := Real.cosh_le_exp_half_sq (u j)
      rw [Real.cosh_eq] at h
      linarith only [h]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,← Real.exp_sum,← sum_div,card_powerset]
      push_cast
      rfl

end
end Signs

end TriangleMoments
