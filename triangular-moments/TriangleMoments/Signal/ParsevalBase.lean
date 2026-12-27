import TriangleMoments.Signal.BandBase

namespace TriangleMoments

/-! Orthogonality over any whole number of periods, indexed from 1. -/
noncomputable section
namespace FourierBand
open Finset Cancellation
open scoped ComplexConjugate Real

private lemma main_root {N : ℕ} (hN : 3 ≤ N) :
    IsPrimitiveRoot (phase (1/N)) N := by
  have h := Complex.isPrimitiveRoot_exp N (by omega)
  rw [phase]
  convert h using 2
  push_cast
  ring

private lemma tone_pow (N i x : ℕ) : tone N i x = (phase (1/N)^i)^x := by
  rw [tone, ← pow_mul, ← zpow_natCast, phase_zpow]
  push_cast
  congr 1
  ring

private lemma root_inj {N i j : ℕ} (hN : 3 ≤ N)
    (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N)
    (he : phase (1/N)^i = phase (1/N)^j) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hz : phase (1/N) ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  have h : phase (1/N)^(i-1) = phase (1/N)^(j-1) := by
    apply mul_right_cancel₀ hz
    rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hi₁, Nat.sub_add_cancel hj₁, he]
  have := (main_root hN).pow_inj (show i-1 < N by omega) (show j-1 < N by omega) h
  omega

theorem tone_ortho {N M i j : ℕ} (hN : 3 ≤ N) (hM : N ∣ M)
    (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) :
    (∑ x ∈ Icc 1 M, tone N i x * conj (tone N j x)) =
      if i = j then (M:ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [Complex.mul_conj', tone, phase_norm, Nat.card_Icc]
  rw [ite_eq_right h]
  let ζ := phase (1/N)
  let u := ζ^i * conj (ζ^j)
  have hz : u ≠ 1 := by
    intro he
    apply h
    apply root_inj hN hi hj
    change ζ^i = ζ^j
    have hjz : conj (ζ^j) ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_pow, ζ, phase_norm])
    apply mul_right_cancel₀ hjz
    rw [Complex.mul_conj' (ζ^j), norm_pow, show ‖ζ‖ = 1 from phase_norm _]
    simpa [u] using he
  have hm : ζ^M = 1 := ((main_root hN).pow_eq_one_iff_dvd M).mpr hM
  have hu : u^M = 1 := by
    unfold u
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i M, Nat.mul_comm j M,
      pow_mul, pow_mul, hm, one_pow, one_pow, map_one, one_mul]
  have hg : (∑ x ∈ range M, u^x) = 0 := by
    rw [geom_sum_eq hz, hu, sub_self, zero_div]
  calc
    _ = ∑ x ∈ range M, u^(x+1) := by
      apply sum_nbij' (fun x => x-1) (fun x => x+1)
      · intro x hx
        have := mem_Icc.mp hx
        exact mem_range.mpr (by omega)
      · intro x hx
        have := mem_range.mp hx
        exact mem_Icc.mpr (by omega)
      · intro x hx
        have := mem_Icc.mp hx
        omega
      · intro x _
        omega
      · intro x hx
        rw [Nat.sub_add_cancel (mem_Icc.mp hx).1, tone_pow, tone_pow]
        simp only [u, ζ, mul_pow, map_pow]
    _ = _ := by simp only [pow_succ, ← sum_mul, hg, zero_mul]

theorem finite_parseval {N M : ℕ} (hN : 3 ≤ N) (hM : N ∣ M)
    {J : Finset ℕ} (hJ : J ⊆ Icc 1 N) (c : ℕ → ℂ) :
    (∑ x ∈ Icc 1 M, ‖∑ i ∈ J, c i * tone N i x‖^2) =
      (M:ℝ) * ∑ i ∈ J, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ J, (c i * conj (c j)) *
          (∑ x ∈ Icc 1 M, tone N i x * conj (tone N j x)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_eq_single_of_mem i hi]
      · rw [tone_ortho hN hM (hJ hi) (hJ hi), ite_eq_left rfl, mul_comm]
      · intro j hj hne
        rw [tone_ortho hN hM (hJ hi) (hJ hj), ite_eq_right (Ne.symm hne), mul_zero]

namespace PV

def series (N : ℕ) (J : Finset ℕ) (c : ℕ → ℂ) (x : ℕ) :=
  ∑ i ∈ J, c i * tone N i x

private lemma weighted_norm (x y : ℂ) :
    ‖x+y‖^2 ≤ 3/2 * ‖x‖^2 + 3 * ‖y‖^2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖)^2 := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖ - 2*‖y‖)]

theorem pair {N M : ℕ} (hN : 3 ≤ N) (hM : N ∣ M)
    {J R : Finset ℕ} (hJ : J ⊆ Icc 1 N) (hR : R ⊆ Icc 1 M)
    (c d f g : ℕ → ℂ) {u v : ℝ} (hf : ∀ x ∈ R, ‖f x‖ ≤ u)
    (hg : ∀ x ∈ R, ‖g x‖ ≤ v) :
    (∑ x ∈ R, ‖f x * series N J c x + g x * series N J d x‖^2) ≤
      (M:ℝ) * ∑ i ∈ J, (3/2*u^2*‖c i‖^2 + 3*v^2*‖d i‖^2) := by
  calc
    _ ≤ ∑ x ∈ R, (3/2*u^2*‖series N J c x‖^2 +
        3*v^2*‖series N J d x‖^2) := by
      refine sum_le_sum fun x hx => (weighted_norm _ _).trans ?_
      rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc 3]
      gcongr
      · exact hf x hx
      · exact hg x hx
    _ ≤ ∑ x ∈ Icc 1 M, (3/2*u^2*‖series N J c x‖^2 +
        3*v^2*‖series N J d x‖^2) :=
      sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => by positivity
    _ = _ := by
      simp only [series, sum_add_distrib, ← mul_sum, finite_parseval hN hM hJ]
      ring

def rot (N l h : ℕ) := tone N l (-(h:ℤ))

theorem rot_norm (N l h : ℕ) : ‖rot N l h‖ = 1 := phase_norm _

theorem rot_gap (N l h : ℕ) :
    ‖1 - rot N l h‖ ≤ (63/10)*((l:ℝ)*h/N) := by
  rw [norm_sub_rev, rot, tone, phase]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, mul_neg, abs_neg,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)

theorem rot_gap_two (N l h : ℕ) : ‖1 - rot N l h‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one, rot_norm]
  norm_num

theorem tone_shift (N l h : ℕ) (x : ℤ) :
    tone N l (x-h) = rot N l h * tone N l x := by
  unfold tone rot
  rw [tone, phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tone_swap (N i x : ℕ) : tone N i x = tone N x i := by
  rw [tone, tone, Int.cast_natCast, Int.cast_natCast, mul_comm (i:ℝ)]

def step (g : ℤ → ℝ) (h : ℕ) (x : ℤ) := g x - g (x-h)

def left (N : ℕ) (A : ℝ) (τ : ℂ) (h l : ℕ) : ℂ :=
  τ * amp N A l * (1 - rot N l h)
def right (N : ℕ) (A : ℝ) (τ : ℂ) (h l : ℕ) : ℂ :=
  τ * amp N A l * rot N l h

theorem carrier_delta (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (l h : ℕ) (x : ℤ) :
    carrier N A τ g l x - carrier N A τ g l (x-h) =
      left N A τ h l * ((g x : ℂ) * tone N l x) +
      right N A τ h l * ((step g h x : ℂ) * tone N l x) := by
  rw [carrier, carrier, tone_shift, left, right, step, Complex.ofReal_sub]
  ring

theorem left_norm {A : ℝ} {τ : ℂ} (hA : 0 ≤ A) (hτ : ‖τ‖ = 1) (N h l : ℕ) :
    ‖left N A τ h l‖ = amp N A l * ‖1 - rot N l h‖ := by
  have hp : 0 ≤ amp N A l := by unfold amp; positivity
  rw [left, norm_mul, norm_mul, hτ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp]

theorem right_norm {A : ℝ} {τ : ℂ} (hA : 0 ≤ A) (hτ : ‖τ‖ = 1) (N h l : ℕ) :
    ‖right N A τ h l‖ = amp N A l := by
  have hp : 0 ≤ amp N A l := by unfold amp; positivity
  rw [right, norm_mul, norm_mul, hτ, one_mul, rot_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp]

end PV

end FourierBand
end

end TriangleMoments
