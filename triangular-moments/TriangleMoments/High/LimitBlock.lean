import TriangleMoments.High.LimitGaps

/-! Two separated blocks give explicit balanced signals. Their amplitude
is a free parameter, so strict inequalities at the rounding boundary suffice. -/
noncomputable section
namespace TriangleMoments.Risk.Blocks
open Finset Moments FixedGrid
variable {N m : ℕ} {s t : Finset ℕ} {u : ℝ}

/-- Two sets of positions on which the signal takes opposite values. -/
structure Pair (N m : ℕ) (s t : Finset ℕ) : Prop where
  left : s ⊆ Icc 1 N
  right : t ⊆ Icc 1 N
  card_left : s.card = m
  card_right : t.card = m

def pulse (s t : Finset ℕ) (u : ℝ) : Signal :=
  fun i => (if i ∈ s then u else 0) - (if i ∈ t then u else 0)

theorem value_bound (hu : 0 ≤ u) (s t : Finset ℕ) (i : ℕ) :
    |pulse s t u i| ≤ u := by
  unfold pulse
  split_ifs <;> simp [abs_of_nonneg hu,hu]

namespace Pair

variable (h : Pair N m s t)
include h

theorem pulse_sum (u : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 N, pulse s t u i * f i) =
      u*((∑ i ∈ s, f i) - ∑ i ∈ t, f i) := by
  simp only [pulse, sub_mul, ite_mul,zero_mul, sum_sub_distrib,←sum_filter,
    show (Icc 1 N).filter (· ∈ s) = s by
      ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => h.left hi),
    show (Icc 1 N).filter (· ∈ t) = t by
      ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => h.right hi),
    ←mul_sum,mul_sub]

theorem balanced (u : ℝ) : (∑ i ∈ Icc 1 N, pulse s t u i) = 0 := by
  simpa [h.card_left,h.card_right] using h.pulse_sum u (fun _ => 1)

theorem mass (hu : 0 ≤ u) :
    (∑ i ∈ Icc 1 N, |pulse s t u i|) ≤ 2*m*u := by
  calc
    _ ≤ ∑ i ∈ Icc 1 N,
        ((if i ∈ s then u else 0) + (if i ∈ t then u else 0)) := by
      refine sum_le_sum fun i _ => ?_
      unfold pulse
      split_ifs <;> simp [abs_of_nonneg hu, hu]
    _ = _ := by
      rw [sum_add_distrib,←sum_filter,←sum_filter]
      have hf {v : Finset ℕ} (hv : v ⊆ Icc 1 N) : (Icc 1 N).filter (· ∈ v) = v := by
        ext i
        simp only [mem_filter]
        exact and_iff_right_of_imp fun hi => hv hi
      simp only [hf h.left,hf h.right,sum_const,nsmul_eq_mul,h.card_left,h.card_right]
      ring

theorem data_bound (hN : 3 ≤ N) (hu : 0 ≤ u) (k r : ℕ) :
    |data N (pulse s t u) r k| ≤ 2*m*u^2/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [data, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ diag N k, |pulse s t u i| * u := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_Icc.mp hi
      have h₀ : 0 ≤ Moments.midpoint N k i := by unfold Moments.midpoint; positivity
      have h₁ : Moments.midpoint N k i ≤ 1 := by
        rw [Moments.midpoint,div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast (show 2*i+k ≤ 2*N by omega)
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg h₀ _)]
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h₀ h₁))
        (value_bound hu _ _ _) (abs_nonneg _) (abs_nonneg _)
    _ ≤ (∑ i ∈ Icc 1 N, |pulse s t u i|) * u := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (Nat.sub_le N k)) (fun _ _ _ => abs_nonneg _)) hu
    _ ≤ _ := by rw [sq,←mul_assoc]; exact mul_le_mul_of_nonneg_right (h.mass hu) hu

theorem unit_zero (hN : 3 ≤ N) (hu : 0 ≤ u) (hs : 4*m*u^2 < (N:ℝ)) :
    record N 1 (pulse s t u) = fun _ _ => 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  funext r k
  have ht : |data N (pulse s t u) r k| < 1/2 :=
    (h.data_bound hN hu k r).trans_lt ((div_lt_iff₀ hn).mpr (by linarith only [hs]))
  rw [record,div_one,rnd, Int.floor_eq_zero_iff, Set.mem_Ico]
  constructor <;> linarith only [abs_lt.mp ht]

end Pair
end TriangleMoments.Risk.Blocks
end
