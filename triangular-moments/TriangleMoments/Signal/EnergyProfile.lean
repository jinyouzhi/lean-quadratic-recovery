import TriangleMoments.Signal.CancelEnvelope
import TriangleMoments.Signal.BandBase

namespace TriangleMoments

/-! The first difference of a tapered primitive and its endpoint identities. -/
noncomputable section
namespace FourierBand
open Cancellation Finset

variable {N L D r : ℕ} {g : ℤ → ℝ}

theorem profile_abs (hg : Profile g N D r) : ∀ i, |g i| ≤ 1 := by
  intro i
  rw [abs_of_nonneg (hg.unit i).1]
  exact (hg.unit i).2

theorem profile_lip (hL : 512 ≤ L) (hLN : L ≤ N)
    (hg : Profile g N (radius N L) (L/18)) :
    ∀ i, |g i-g (i-1)| ≤ (L:ℝ)/N := by
  intro i
  have hd := (radius_bounds (by omega : 0 < L) hLN).1
  have hp : 0 < radius N L := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hd
    omega
  have h := hg.smooth 1 (by omega) (i-1)
  change |g (i-1+1) - g (i-1)| ≤ (1/(radius N L:ℝ))^1 at h
  rw [sub_add_cancel, pow_one] at h
  apply h.trans
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (L:ℝ)]
  exact_mod_cast hd

variable {s : Finset ℕ} {A : ℝ} {τ : ℂ} {σ : ℕ → ℝ}

private lemma off (hg : Profile g N D r) (x : ℤ) (hx : x ≤ 0 ∨ (N:ℤ) ≤ x) :
    primitive N A τ g s σ x = 0 := by
  have h : g x = 0 := by
    by_contra h
    have := hg.supp x h
    omega
  simp [primitive, carrier, h]

private lemma signal_out (hg : Profile g N D r) (x : ℤ) (hx : x ≤ 0 ∨ (N:ℤ) < x) :
    signal N A τ g s σ x = 0 := by
  rw [signal_diff, off hg x (by omega), off hg (x-1) (by omega), sub_self]

theorem complex_window (hg : Profile g N D r) (x h : ℕ) :
    (∑ j ∈ range h, if x-j ∈ Icc 1 N then signal N A τ g s σ (x-j : ℕ) else 0) =
      primitive N A τ g s σ x - primitive N A τ g s σ ((x:ℤ)-h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih]
    have he : (if x-h ∈ Icc 1 N then signal N A τ g s σ (x-h : ℕ) else 0) =
        signal N A τ g s σ ((x:ℤ)-h) := by
      split
      · next hh =>
          obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
          rw [Nat.cast_sub (by omega : h ≤ x)]
      · next hh =>
          rw [mem_Icc] at hh
          exact (signal_out hg ((x:ℤ)-h) (by omega)).symm
    rw [he, signal_diff, Nat.cast_succ, ← sub_sub]
    ring

theorem complex_zero_sum (hg : Profile g N D r) :
    (∑ i ∈ Icc 1 N, signal N A τ g s σ i) = 0 := by
  calc
    _ = ∑ i ∈ range N, (primitive N A τ g s σ (↑(i+1:ℕ)) -
          primitive N A τ g s σ i) := by
      apply sum_nbij' (fun i => i-1) (fun i => i+1)
      · intro i hi
        have := mem_Icc.mp hi
        exact mem_range.mpr (by omega)
      · intro i hi
        have := mem_range.mp hi
        exact mem_Icc.mpr (by omega)
      · intro i hi
        have := mem_Icc.mp hi
        omega
      · intro i _
        omega
      · intro i hi
        have h := (mem_Icc.mp hi).1
        rw [signal_diff, Nat.sub_add_cancel h, Nat.cast_sub h, Nat.cast_one]
    _ = _ := by
      rw [sum_range_sub (fun i : ℕ => primitive N A τ g s σ i),
        Nat.cast_zero, off hg N (Or.inr le_rfl), off hg 0 (Or.inl le_rfl), sub_self]

end FourierBand
end

end TriangleMoments
