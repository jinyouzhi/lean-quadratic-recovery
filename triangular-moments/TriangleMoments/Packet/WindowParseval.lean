import TriangleMoments.Signal.ParsevalAtom

namespace TriangleMoments

/-! Weighted counterpart of FourierBand.primitive_parseval.
The coefficients have no sign or magnitude restrictions. Two periods suffice, with no
support condition on the envelope. For large shifts it is important to
bound both the rotation and the envelope increment by 2. -/
noncomputable section
namespace Packet
open Finset FourierBand

variable {s : Finset ℕ} {g : ℤ → ℝ} {N L K : ℕ} {A : ℝ} {τ : ℂ}

private lemma shift_step (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N)
    (h : ℕ) (x : ℤ) : |PV.step g h x| ≤ (h:ℝ)*((L:ℝ)/N) := by
  induction h with
  | zero => simp [PV.step]
  | succ h ih =>
    rw [PV.step, Nat.cast_succ, Nat.cast_succ, ← sub_sub]
    apply (abs_sub_le (g x) (g (x-h)) _).trans
    rw [add_mul, one_mul]
    exact add_le_add ih (hlip (x-h))

private lemma envelope_shift (_hN : 3 ≤ N) (hg : ∀ i, |g i| ≤ 1)
    (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N)
    (h : ℕ) (_hh : 1 ≤ h) (x : ℕ) :
    ‖(PV.step g h x:ℂ)‖ ≤ min 2 ((L:ℝ)*h/N) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine le_min ?_ ((shift_step hlip h x).trans ?_)
  · rw [PV.step]
    exact (abs_sub _ _).trans ((add_le_add (hg _) (hg _)).trans_eq (by norm_num))
  · rw [← mul_div_assoc, mul_comm (h:ℝ)]

private lemma balance_shift (N L h l : ℕ) (hl : L ≤ l) :
    3/2*‖1 - PV.rot N l h‖^2 + 3*(min 2 ((L:ℝ)*h/N))^2 ≤
      64*(min 1 ((l:ℝ)*h/N))^2 := by
  have hr : 0 ≤ (l:ℝ)*h/N := by positivity
  rcases le_total ((l:ℝ)*h/N) 1 with h₁|h₁
  · rw [min_eq_right h₁]
    have hv : min 2 ((L:ℝ)*h/N) ≤ (l:ℝ)*h/N :=
      (min_le_right _ _).trans (by gcongr)
    calc
      _ ≤ 3/2*((63/10)*((l:ℝ)*h/N))^2 + 3*((l:ℝ)*h/N)^2 := by
        gcongr
        exact PV.rot_gap _ _ _
      _ ≤ _ := by nlinarith only [sq_nonneg ((l:ℝ)*h/N)]
  · rw [min_eq_left h₁]
    calc
      _ ≤ 3/2*(2:ℝ)^2 + 3*2^2 := by
        gcongr
        · exact PV.rot_gap_two _ _ _
        · exact min_le_left _ _
      _ ≤ _ := by norm_num

theorem weighted_parseval (hN : 3 ≤ N) (hL : 1 ≤ L) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : ∀ i, |g i| ≤ 1) (hlip : ∀ i, |g i - g (i-1)| ≤ (L:ℝ)/N)
    (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ N) (σ : ℕ → ℝ) :
    (∑ x ∈ Icc 1 (N+h),
      ‖primitive N A τ g s σ x - primitive N A τ g s σ ((x:ℤ)-h)‖^2) ≤
      128*(N:ℝ)*∑ l ∈ s, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 * (σ l)^2 := by
  let c := fun l => PV.left N A τ h l * (σ l:ℂ)
  let d := fun l => PV.right N A τ h l * (σ l:ℂ)
  let u := fun x : ℕ => (g x:ℂ)
  let v := fun x : ℕ => (PV.step g h x:ℂ)
  let b := min 2 ((L:ℝ)*h/N)
  have he (x : ℕ) :
      primitive N A τ g s σ x - primitive N A τ g s σ ((x:ℤ)-h) =
      u x * PV.series N s c x + v x * PV.series N s d x := by
    rw [primitive, primitive, ← sum_sub_distrib, PV.series, PV.series, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← sub_mul, PV.carrier_delta]
    dsimp [u, v, c, d]
    ring
  have hu' (x : ℕ) : ‖u x‖ ≤ 1 := by
    rw [show u x = (g x:ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hg x
  have hv' (x : ℕ) : ‖v x‖ ≤ b := envelope_shift hN hg hlip h hh x
  have hJ : s ⊆ Icc 1 N := by
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hl)
    exact mem_Icc.mpr ⟨hL.trans h₁,by omega⟩
  have hR : Icc 1 (N+h) ⊆ Icc 1 (2*N) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  simp_rw [he]
  apply (PV.pair hN (dvd_mul_left N 2) hJ hR c d u v
    (fun x _ => hu' x) (fun x _ => hv' x)).trans
  calc
    _ ≤ ((2*N:ℕ):ℝ) * ∑ l ∈ s,
        64*((amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 * (σ l)^2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) (by positivity)
      have hbal := balance_shift N L h l (mem_Icc.mp (hs hl)).1
      dsimp only [c, d, b]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, PV.left_norm hA hτ,
        PV.right_norm hA hτ, mul_pow _ |σ l|, mul_pow _ |σ l|, sq_abs]
      linarith only [mul_le_mul_of_nonneg_left hbal (by positivity : 0 ≤ (amp N A l)^2*(σ l)^2)]
    _ = _ := by rw [← mul_sum]; push_cast; ring

end Packet
end

end TriangleMoments
