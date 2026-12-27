import TriangleMoments.Tools.SignsTail

namespace TriangleMoments

/- A quadratic gain and finitely many two-sided linear constraints can be
   treated together by summing over the cube. Each failed constraint incurs
   a nonnegative penalty of at least one, with a small uniform average. -/
namespace Signs
noncomputable section
open Finset
variable {κ : Type*} [DecidableEq κ]

variable {ι : Type*}

/-- One choice of signs attains the requested gain and satisfies every
    constraint simultaneously. No positive lower bound on M is needed. -/
theorem choose (s : Finset κ) (A : Finset ι) (d : ι → κ → ℝ) (U : ι → ℝ)
    (G : (κ → ℝ) → ℝ) (H : κ → κ → ℝ) {R B M : ℝ}
    (hR : 0 < R) (hB : 0 < B)
    (hU : ∀ i ∈ A, 0 < U i)
    (hV : ∀ i ∈ A, 2*R*(∑ j ∈ s, (d i j)^2) ≤ (U i)^2)
    (hG : ∀ σ : κ → ℝ, (∀ j, |σ j| = 1) →
      G σ = ∑ j ∈ s, ∑ k ∈ s, H j k * σ j * σ k)
    (hD : 2*B ≤ ∑ j ∈ s, H j j)
    (hM : ∀ σ : κ → ℝ, (∀ j, |σ j| = 1) → G σ ≤ M)
    (hsmall : (A.card:ℝ)*2*Real.exp (-R)*M < B) :
    ∃ σ : κ → ℝ, (∀ j, |σ j| = 1) ∧
      (∀ i ∈ A, |∑ j ∈ s, d i j * σ j| ≤ U i) ∧ B ≤ G σ := by
  classical
  have hp : 0 < (s.powerset.card:ℝ) := by rw [card_powerset]; positivity
  have htrace : (s.powerset.card:ℝ)*(2*B) ≤ ∑ t ∈ s.powerset, G (spin t) := by
    refine (mul_le_mul_of_nonneg_left hD hp.le).trans_eq ?_
    rw [← cube_trace]
    exact sum_congr rfl fun t _ => (hG (spin t) (spin_abs t)).symm
  have hm : 0 ≤ M := by
    have hz : (∑ t ∈ s.powerset, G (spin t)) ≤ (s.powerset.card:ℝ)*M := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun t _ => hM (spin t) (spin_abs t)
    exact (show 0 ≤ 2*B by positivity).trans (le_of_mul_le_mul_left (htrace.trans hz) hp)
  let W (t : Finset κ) := ∑ i ∈ A, penalty s (d i) R (U i) t
  have hw : (∑ t ∈ s.powerset, W t) ≤ (s.powerset.card:ℝ)*(A.card*2*Real.exp (-R)) := by
    unfold W
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ A, (s.powerset.card:ℝ)*(2*Real.exp (-R)) :=
        sum_le_sum fun i hi => penalty_sum hR (hU i hi) (hV i hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  by_contra hno
  have hpoint (t : Finset κ) : G (spin t) ≤ B + W t*M := by
    by_cases ha : ∀ i ∈ A, |∑ j ∈ s, d i j * spin t j| ≤ U i
    · have hlt : G (spin t) < B := lt_of_not_ge fun h =>
        hno ⟨spin t,spin_abs t,ha,h⟩
      have hw₀ : 0 ≤ W t := sum_nonneg fun _ _ => penalty_nonneg _ _ _ _ _
      exact hlt.le.trans (le_add_of_nonneg_right (mul_nonneg hw₀ hm))
    · obtain ⟨i,hi,hbad⟩ := not_forall.mp ha |>.imp fun i hh => not_imp.mp hh
      have hw₁ : 1 ≤ W t := (penalty_ge hR (hU i hi) hbad).trans
        (single_le_sum (f:=fun j => penalty s (d j) R (U j) t)
          (fun _ _ => penalty_nonneg _ _ _ _ _) hi)
      exact (hM (spin t) (spin_abs t)).trans
        ((le_mul_of_one_le_left hm hw₁).trans (le_add_of_nonneg_left hB.le))
  have hup := sum_le_sum (s:=s.powerset) (fun t _ => hpoint t)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at hup
  have hend := (htrace.trans hup).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw hm))
  linarith only [hend,mul_lt_mul_of_pos_left hsmall hp]

end
end Signs

end TriangleMoments
