import TriangleMoments.Packet.Stack
import TriangleMoments.Packet.Point
import TriangleMoments.Signal.EnergyProfile

/-! Deterministic size estimates for a sum of separated packets. -/
noncomputable section
namespace TriangleMoments.Packet.Family
open Finset FourierBand Cancellation

variable {B : Finset ℕ} {L M N : ℕ} {A : ℝ} {g : ℤ → ℝ}
  {ε : (Σ _ : ℕ, ℕ) → ℝ} (h : Family B L M)
include h

/-- Successive square roots at least double, so the last scale controls
the sum of the square roots, even for a family with missing scales. -/
theorem root_sum : (∑ H ∈ B, Real.sqrt H) ≤ 2*Real.sqrt M := by
  induction B using induction_on_max generalizing M with
  | empty => rw [sum_empty]; positivity
  | insert H B hmax ih =>
    have hj (J : ℕ) (hJ : J ∈ B) : 4*J ≤ H :=
      h.sep J (mem_insert_of_mem hJ) H (mem_insert_self _ _) (hmax J hJ)
    have hsub : Family B L (H/4) := by
      refine ⟨h.start, fun J hJ => ⟨(h.bounds J (mem_insert_of_mem hJ)).1, ?_⟩,
        fun I hI J hJ => h.sep I (mem_insert_of_mem hI) J (mem_insert_of_mem hJ)⟩
      have := hj J hJ
      omega
    have hs : 2*Real.sqrt ↑(H/4 : ℕ) ≤ Real.sqrt H := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact_mod_cast (show 2^2*(H/4) ≤ H by omega)
    have hm : Real.sqrt H ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (by exact_mod_cast (h.bounds H (mem_insert_self _ _)).2)
    rw [sum_insert (fun hz => lt_irrefl _ (hmax H hz))]
    linarith only [ih hsub,hs,hm]

/-- The complex signal is bounded in modulus for every sign choice. -/
theorem unit_bound (hN : 128 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N)
    (hA : 0 ≤ A) (ha : A*Real.sqrt M ≤ Real.sqrt N/4096)
    (hg : Profile g N (radius N L) (L/18)) (hε : ∀ j, |ε j| = 1) (x : ℤ) :
    ‖FourierBand.signal N A tilt g (B.biUnion band) (combine B ε) x‖ ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < Real.sqrt N := by positivity
  rw [FourierBand.signal, sum_biUnion h.disjoint]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ H ∈ B, 256*A*Real.sqrt H/Real.sqrt N := by
      refine sum_le_sum fun H hH => ?_
      have hlip (i : ℤ) : |g i - g (i-1)| ≤ (H:ℝ)/N := by
        apply (profile_lip hL hLN hg i).trans
        exact div_le_div_of_nonneg_right (by exact_mod_cast (h.bounds H hH).1) (by positivity)
      apply le_trans _ (point (by omega : 3 ≤ N) (h.positive hH) hA tilt_unit
        (profile_abs hg) hlip (ε:=fun j => ε ⟨H,j⟩) (fun j => hε _) x)
      apply le_of_eq
      unfold FourierBand.signal
      exact congrArg norm (sum_congr rfl fun l hl => by rw [h.localize hH hl])
    _ = 256*A*(∑ H ∈ B, Real.sqrt H)/Real.sqrt N := by rw [← sum_div, ← mul_sum]
    _ ≤ 1 := by
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left h.root_sum (by positivity : 0 ≤ 256*A),ha,hp]

/-- The weighted coefficient mass needed by the high-order cancellation
estimate. Each coefficient is at most its frequency index in absolute value. -/
theorem mass_bound (hN : 128 ≤ N) (hL : 512 ≤ L) (hM : 12*M ≤ N)
    (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096) (hε : ∀ j, |ε j| = 1) :
    (∑ j ∈ B.biUnion band, |combine B ε j| * amp N A j) ≤ (N:ℝ)^3 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : A ≤ N := by
    linarith only [hA', Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn),hn]
  have hs : Real.sqrt N ≤ (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, le_self_pow₀ hn (by decide)⟩
  have hc : ((B.biUnion band).card:ℝ) ≤ N := by
    have ht := card_le_card h.subset
    rw [Nat.card_Icc] at ht
    exact_mod_cast (show (B.biUnion band).card ≤ N by omega)
  calc
    _ ≤ ∑ _j ∈ B.biUnion band, A*Real.sqrt N := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨H,hH,hj⟩ := mem_biUnion.mp hj
      have he := (single_le_sum (f:=fun l => combine B ε l ^ 2)
        (fun l _ => sq_nonneg _) hj).trans (h.second ε hε H hH)
      have hl : (H:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
      have hh : (512:ℝ) ≤ H := by exact_mod_cast hL.trans (h.bounds H hH).1
      have hp : (0:ℝ) < j := by linarith
      have hb : |combine B ε j| ≤ j := by
        rw [← sq_le_sq₀ (abs_nonneg _) hp.le, sq_abs]
        nlinarith only [he, hl, hh]
      rw [amp, ← mul_div_assoc, div_le_iff₀ hp, mul_comm |combine B ε j|]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((B.biUnion band).card:ℝ)*(A*Real.sqrt N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N:ℝ)*(N*N) := by gcongr
    _ = _ := by ring

end TriangleMoments.Packet.Family
end
