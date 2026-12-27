import TriangleMoments.Packet.PointGrid

/-! Translated squares are bounded in aggregate, for every phase and every step. -/
noncomputable section
namespace TriangleMoments.Packet.Wave
open Finset FourierBand Cancellation
open scoped ComplexConjugate
variable {N H : ℕ}

def P (N H : ℕ) (s : Bool) (x : ℤ) (j : ℕ) : ℂ :=
  F N H s x j H * (D N H s x j)^2

def pair (N H : ℕ) (x : ℤ) (j : ℕ) : ℂ :=
  (P N H true x j + P N H false x j)/2

theorem P_norm (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x : ℤ) :
    (∑ j ∈ nodes H, ‖P N H s x j‖) = energy H := by
  simp only [P,norm_mul,norm_pow,F_norm,one_mul,D_energy hH]

private theorem cross (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x y : ℤ) :
    (∑ j ∈ nodes H, ‖D N H s x j - D N H s (x-1) j‖ * ‖D N H s y j‖) ≤
      ratio N H * energy H := by
  refine le_of_sq_le_sq ?_ (by unfold ratio energy; positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq (nodes H)
    (fun j => ‖D N H s x j - D N H s (x-1) j‖)
    (fun j => ‖D N H s y j‖)).trans ?_
  rw [D_energy hH]
  apply (mul_le_mul_of_nonneg_right (D_diff hH N s x)
    (show 0 ≤ energy H by unfold energy; positivity)).trans_eq
  ring

private theorem P_step (N H : ℕ) (s : Bool) (x : ℤ) (j : ℕ) :
    ‖P N H s x j - P N H s (x-1) j‖ ≤
      ratio N H * ‖D N H s x j‖^2 +
      (‖D N H s x j - D N H s (x-1) j‖ * ‖D N H s x j‖ +
       ‖D N H s x j - D N H s (x-1) j‖ * ‖D N H s (x-1) j‖) := by
  let a := D N H s x j
  let b := D N H s (x-1) j
  let f := F N H s x j H
  let g := F N H s (x-1) j H
  have hg : ‖g‖ = 1 := F_norm _ _ _ _ _ _
  have hf : ‖f-g‖ ≤ ratio N H := by
    unfold f g
    rw [F_step, ← one_sub_mul, norm_mul, F_norm, mul_one]
    exact rot_bound N le_rfl
  change ‖f*a^2 - g*b^2‖ ≤ _
  rw [show f*a^2 - g*b^2 = (f-g)*a^2 + g*((a-b)*(a+b)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,norm_mul,hg,one_mul,norm_mul,←mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_add_le a b) (norm_nonneg _))

theorem P_diff (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x : ℤ) :
    (∑ j ∈ nodes H, ‖P N H s x j - P N H s (x-1) j‖) ≤
      3 * ratio N H * energy H := by
  apply (sum_le_sum fun j (_hj : j ∈ nodes H) => P_step N H s x j).trans
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,D_energy hH]
  linarith only [cross hH N s x x,cross hH N s x (x-1)]

private theorem norm_half (a b : ℂ) : ‖(a+b)/2‖ ≤ (‖a‖+‖b‖)/2 := by
  rw [norm_div, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

theorem pair_norm (hH : 1 ≤ H) (N : ℕ) (x : ℤ) :
    (∑ j ∈ nodes H, ‖pair N H x j‖) ≤ energy H := by
  apply (sum_le_sum fun j (_hj : j ∈ nodes H) =>
    norm_half (P N H true x j) (P N H false x j)).trans
  rw [←sum_div, sum_add_distrib,P_norm hH,P_norm hH]
  linarith

theorem pair_diff (hH : 1 ≤ H) (N : ℕ) (x : ℤ) :
    (∑ j ∈ nodes H, ‖pair N H x j - pair N H (x-1) j‖) ≤
      3 * ratio N H * energy H := by
  have point (j : ℕ) : pair N H x j - pair N H (x-1) j =
      ((P N H true x j - P N H true (x-1) j) +
        (P N H false x j - P N H false (x-1) j))/2 := by
    unfold pair
    ring
  simp_rw [point]
  apply (sum_le_sum fun j (_hj : j ∈ nodes H) =>
    norm_half (P N H true x j - P N H true (x-1) j)
      (P N H false x j - P N H false (x-1) j)).trans
  rw [←sum_div,sum_add_distrib]
  linarith only [P_diff hH N true x,P_diff hH N false x]

end TriangleMoments.Packet.Wave
end
