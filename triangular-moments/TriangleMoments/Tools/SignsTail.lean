import TriangleMoments.Tools.SignsCube

namespace TriangleMoments

namespace Signs
noncomputable section
open Finset
variable {κ : Type*} [DecidableEq κ]

variable {s : Finset κ} {d : κ → ℝ} {R U : ℝ}

/-- Exponential majorant of the event x ≥ U at the tilt 2R/U. -/
def excess (R U x : ℝ) := Real.exp (2*R/U*x - 2*R)

private theorem excess_ge (hR : 0 < R) (hU : 0 < U) {x : ℝ} (hx : U ≤ x) :
    1 ≤ excess R U x := by
  have he : 2*R ≤ 2*R/U*x := calc
    _ = 2*R/U*U := (div_mul_cancel₀ _ hU.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  exact Real.one_le_exp (sub_nonneg.mpr he)

omit [DecidableEq κ] in
private theorem tilted_energy (hR : 0 < R) (hU : 0 < U)
    (hV : 2*R*(∑ j ∈ s, (d j)^2) ≤ U^2) :
    (∑ j ∈ s, (2*R/U*d j)^2)/2 ≤ R := by
  simp_rw [mul_pow,← mul_sum]
  field_simp
  linarith only [hV]

theorem excess_sum (hR : 0 < R) (hU : 0 < U)
    (hV : 2*R*(∑ j ∈ s, (d j)^2) ≤ U^2) :
    (∑ t ∈ s.powerset, excess R U (∑ j ∈ s, d j * spin t j)) ≤
      (s.powerset.card:ℝ)*Real.exp (-R) := by
  have hc : ∀ t : Finset κ, excess R U (∑ j ∈ s, d j * spin t j) =
      Real.exp (∑ j ∈ s, 2*R/U*d j * spin t j) / Real.exp (2*R) := by
    intro t
    rw [excess,Real.exp_sub,Finset.mul_sum]
    simp_rw [← mul_assoc]
  simp_rw [hc, ← sum_div]
  rw [div_le_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add,show -R+2*R = R by ring]
  exact (cube_mgf s (fun j => 2*R/U*d j)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (tilted_energy hR hU hV)) (Nat.cast_nonneg _))

def penalty (s : Finset κ) (d : κ → ℝ) (R U : ℝ) (t : Finset κ) :=
  excess R U (∑ j ∈ s, d j * spin t j) + excess R U (-(∑ j ∈ s, d j * spin t j))

theorem penalty_nonneg (s : Finset κ) (d : κ → ℝ) (R U : ℝ) (t : Finset κ) :
    0 ≤ penalty s d R U t := by
  unfold penalty excess
  positivity

theorem penalty_ge {t : Finset κ} (hR : 0 < R) (hU : 0 < U)
    (h : ¬ |∑ j ∈ s, d j * spin t j| ≤ U) :
    1 ≤ penalty s d R U t := by
  unfold penalty
  rcases lt_abs.mp (lt_of_not_ge h) with h|h
  · exact (excess_ge hR hU h.le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (excess_ge hR hU (show U ≤ -(∑ j ∈ s, d j * spin t j) by linarith only [h])).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem penalty_sum (hR : 0 < R) (hU : 0 < U)
    (hV : 2*R*(∑ j ∈ s, (d j)^2) ≤ U^2) :
    (∑ t ∈ s.powerset, penalty s d R U t) ≤
      (s.powerset.card:ℝ)*(2*Real.exp (-R)) := by
  have hV' : 2*R*(∑ j ∈ s, (-d j)^2) ≤ U^2 := by simpa only [neg_sq] using hV
  have hneg := excess_sum (d:=fun j => -d j) hR hU hV'
  simp only [neg_mul,sum_neg_distrib] at hneg
  rw [show (s.powerset.card:ℝ)*(2*Real.exp (-R)) =
    (s.powerset.card:ℝ)*Real.exp (-R)+(s.powerset.card:ℝ)*Real.exp (-R) by ring]
  unfold penalty
  rw [sum_add_distrib]
  exact add_le_add (excess_sum hR hU hV) hneg

end
end Signs

end TriangleMoments
