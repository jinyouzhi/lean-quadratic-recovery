import TriangleMoments.Signal.CancelDataBand

namespace TriangleMoments

/-! Uniform control of the infinite data array. At high orders only the
support of the envelope and the coordinate bound on admissible signals are needed. -/

noncomputable section
namespace FourierBand
open Cancellation Finset

variable {N L K t : ℕ} {A : ℝ} {τ : ℂ} {g : ℤ → ℝ} {s : Finset ℕ} {σ : ℕ → ℝ}

namespace CancelData

lemma primitive_zero {x : ℤ} (hx : g x = 0) (N : ℕ) (A : ℝ) (τ : ℂ)
    (s : Finset ℕ) (σ : ℕ → ℝ) :
    primitive N A τ g s σ x = 0 := by
  simp [primitive, carrier, hx]

lemma signal_zero (hN : 64 ≤ N) (hg : Profile g N (radius N L) (L/18))
    (A : ℝ) (τ : ℂ) (s : Finset ℕ) (σ : ℕ → ℝ) {x : ℕ} (hx : 3*N < 4*x) :
    signal N A τ g s σ x = 0 := by
  have hz : ∀ y : ℤ, (x:ℤ)-1 ≤ y → g y = 0 := by
    intro y hy
    by_contra hn
    have := (hg.outside y hn).2
    omega
  rw [signal_diff, primitive_zero (hz _ (by omega)), primitive_zero (hz _ le_rfl), sub_self]

lemma data_bound (hN : 64 ≤ N) {a : ℕ → ℝ} (ha : Model.Admissible N a)
    (hcut : ∀ x, 3*N < 4*x → a x = 0) (t k : ℕ) :
    |Moments.data N a t k| ≤ ((3:ℝ)/4)^t := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Moments.data, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Moments.diag N k, ((3:ℝ)/4)^t := by
      apply sum_le_sum
      intro i hi
      rw [Moments.diag, mem_Icc] at hi
      by_cases h : 3*N < 4*(i+k)
      · rw [hcut _ h, mul_zero, abs_zero]
        positivity
      have hp : Moments.midpoint N k i ≤ 3/4 := by
        rw [Moments.midpoint, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast (show (2*i+k)*4 ≤ 3*(2*N) by omega)
      have hp₀ : 0 ≤ Moments.midpoint N k i := by
        unfold Moments.midpoint
        positivity
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hp₀]
      have h₁ := ha.1 i (mem_Icc.mpr (by omega))
      have h₂ := ha.1 (i+k) (mem_Icc.mpr (by omega))
      calc
        _ ≤ ((3:ℝ)/4)^t * 1 * 1 :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hp₀ hp t) h₁ (by positivity) (by positivity))
            h₂ (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (show (Moments.diag N k).card ≤ N by
        rw [Moments.diag, Nat.card_Icc]
        omega)

lemma high (hN : 64 ≤ N) (hg : Profile g N (radius N L) (L/18))
    (ha : Model.Admissible N (aRe N A τ g s σ))
    (hb : Model.Admissible N (aIm N A τ g s σ)) (t k : ℕ) :
    |Moments.data N (aRe N A τ g s σ) t k -
      Moments.data N (aIm N A τ g s σ) t k| ≤ 2 * ((3:ℝ)/4)^t := by
  have h (x : ℕ) := signal_zero hN hg A τ s σ (x := x)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (data_bound hN ha (fun x hx => by rw [aRe, h x hx, Complex.zero_re]) t k)
    (data_bound hN hb (fun x hx => by rw [aIm, h x hx, Complex.zero_im]) t k))

/-- Sum the uniform estimate below the cutoff and the geometric estimate above it. -/
theorem total {a b : Moments.Signal} {B : ℝ}
    (hlo : ∀ t ≤ L, ∀ k, |Moments.data N a t k - Moments.data N b t k| ≤ B)
    (hhi : ∀ t k, |Moments.data N a t k - Moments.data N b t k| ≤
      2 * ((3:ℝ)/4)^t) :
    MomentDistance.closeSum N (Moments.data N a) (Moments.data N b)
      (N * ((L:ℝ)+1) * B + 8*N*((3:ℝ)/4)^L) := by
  let F (k t : ℕ) := |Moments.data N a t k - Moments.data N b t k|
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3:ℝ)/4 < 1)
  have hsum (k : ℕ) : Summable (F k) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => hhi t k)
      (hgeom.mul_left 2).summable
  refine ⟨hsum, fun t k hk => (MomentDistance.zero_lag_tail a t k hk).trans
    (MomentDistance.zero_lag_tail b t k hk).symm, ?_⟩
  have htail (k : ℕ) : (∑' t, F k (t+L)) ≤ 8 * ((3:ℝ)/4)^L := by
    have he := hgeom.mul_left (2 * ((3:ℝ)/4)^L)
    have hb (t : ℕ) : F k (t+L) ≤ 2 * ((3:ℝ)/4)^L * ((3:ℝ)/4)^t :=
      (hhi (t+L) k).trans_eq (by rw [pow_add]; ring)
    have hs : Summable (fun t => F k (t+L)) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb he.summable
    apply ((hs.tsum_le_tsum hb he.summable).trans_eq he.tsum_eq).trans_eq
    ring
  have hB : 0 ≤ B := (abs_nonneg _).trans (hlo 0 (Nat.zero_le L) 0)
  calc
    _ ≤ ∑ _k ∈ range N, (((L:ℝ)+1) * B + 8*((3:ℝ)/4)^L) := by
      apply sum_le_sum
      intro k _
      change (∑' t, F k t) ≤ _
      rw [← (hsum k).sum_add_tsum_nat_add L]
      apply add_le_add _ (htail k)
      calc
        _ ≤ ∑ _t ∈ range L, B :=
          sum_le_sum fun t ht => hlo t (mem_range.mp ht).le k
        _ ≤ _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end CancelData
/-- Total error in the two infinite arrays of normalized power readings. -/
theorem data_close_weighted (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18))
    (ha : Model.Admissible N (aRe N A τ g s σ))
    (hb : Model.Admissible N (aIm N A τ g s σ)) :
    MomentDistance.closeSum N (Moments.data N (aRe N A τ g s σ))
      (Moments.data N (aIm N A τ g s σ))
      (8*N*(((L/4:ℕ):ℝ)+1)*(∑ j ∈ s, |σ j| * amp N A j)^2*(9/32:ℝ)^(L/18) + 8*N*(3/4:ℝ)^(L/4)) := by
  have h := CancelData.total (L := L/4)
    (fun _ ht => CancelData.low hN hL hLN hK hs hA hτ hg (σ:=σ) (by omega))
    (CancelData.high hN hg ha hb)
  convert h using 1
  ring

theorem data_close (hN : 64 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N) (hK : 4*K ≤ N)
    (hs : s ⊆ Icc L K) (hA : 0 ≤ A) (hτ : ‖τ‖ = 1)
    (hg : Profile g N (radius N L) (L/18)) (hσ : ∀ j, |σ j| = 1)
    (ha : Model.Admissible N (aRe N A τ g s σ))
    (hb : Model.Admissible N (aIm N A τ g s σ)) :
    MomentDistance.closeSum N (Moments.data N (aRe N A τ g s σ))
      (Moments.data N (aIm N A τ g s σ))
      (8*N*(((L/4:ℕ):ℝ)+1)*(∑ j ∈ s, amp N A j)^2*(9/32:ℝ)^(L/18) + 8*N*(3/4:ℝ)^(L/4)) := by
  simpa only [hσ,one_mul] using data_close_weighted hN hL hLN hK hs hA hτ hg ha hb

end FourierBand
end

end TriangleMoments
