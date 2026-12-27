import TriangleMoments.Rate.SmallData
import TriangleMoments.Signal.CancelData
import TriangleMoments.Signal.MaxGain

namespace TriangleMoments

/-! The lower bound at every exponent below one. The very same signs
control the two sets of progression sums and the triangular gap. -/
noncomputable section
namespace Risk
open Filter Finset Real Moments FixedGrid MomentDistance FourierBand Cancellation
variable {N L K b : ℕ} {α β q δ B : ℝ} {a a' : Signal}

theorem same_codes (ha : Model.Admissible N a) (ha' : Model.Admissible N a')
    (hh : closeSum N (data N a) (data N a') δ) (hq : 0 < q) (hs : 4*δ < q)
    (hB : 0 ≤ B) (hgap : B ≤ triangular N a - triangular N a') :
    ∃ u v : Signal, Model.Admissible N u ∧ Model.Admissible N v ∧
      record N q u = record N q v ∧ B/2 ≤ |triangular N u - triangular N v| := by
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := avoid hh hq hs
  have ht0 : 0 ≤ t := by linarith
  have hr : |Real.sqrt t| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
    exact ht'
  refine ⟨scale (Real.sqrt t) a,scale (Real.sqrt t) a',scale_ok ha hr,scale_ok ha' hr,?_,?_⟩
  · funext s k
    rw [record,record,scale_data,scale_data,Real.sq_sqrt ht0]
    exact he s k
  rw [scale_tri,scale_tri,Real.sq_sqrt ht0,← mul_sub,abs_mul,abs_of_nonneg ht0]
  exact (le_of_eq (by ring : B/2 = 1/2*B)).trans
    (mul_le_mul ht (hgap.trans (le_abs_self _)) hB ht0)

theorem fixed_band (h : Setup N L K α) (ha : α < 1)
    (hq : (2:ℝ)^(-((L:ℝ)/1024)) < (1/2:ℝ)^b) :
    ∃ a a' : Signal, Model.Admissible N a ∧ Model.Admissible N a' ∧
      record N ((1/2)^b) a = record N ((1/2)^b) a' ∧
      gain α / 2 * N * Real.log N ^ 3 ≤ |triangular N a - triangular N a'| := by
  have hN := h.big
  have hL := h.start
  have hLK := h.stop
  have hK := h.freq
  have hLN : L ≤ N := by omega
  have hs : Icc L K ⊆ Icc L K := Subset.rfl
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have hB : 0 < gain α * N * Real.log N ^ 3 := by
    have := gain_pos ha
    positivity
  have hg := paper_profile (by omega : 4 ≤ N) (by omega : 0 < L) (by have := h.eight; omega : 8*L ≤ N)
  have hA : 0 ≤ Real.log N/32 := by positivity
  have hcard : ((Icc L K).card:ℝ)*(4*(Real.log N)^3) ≤ N := by
    apply le_trans _ h.cap
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (Icc L K).card ≤ K by rw [Nat.card_Icc]; omega)
  obtain ⟨σ,hσ,hre,him,hd⟩ := gain_exists hN (by omega) hLN hK hs rfl hg h.root
    h.logpow hB h.diag h.prob hcard
  have hx := data_close (by omega : 64 ≤ N) (by omega) hLN hK hs hA tilt_unit hg hσ hre him
  have hm := amp_sum (by omega : 3 ≤ N) hK hs (rfl : Real.log N/32 = _)
  have h0 : 0 ≤ ∑ j ∈ Icc L K, amp N (Real.log N/32) j :=
    sum_nonneg fun j _ => by unfold amp; positivity
  have hδ := (raw_total (by omega) hLN h0 hm).trans_lt
    ((total_rate (by omega) hL h.room).trans_lt hq)
  rw [show gain α/2*N*Real.log N^3 = (gain α*N*Real.log N^3)/2 by ring]
  exact same_codes hre him hx (by positivity) hδ hB.le hd

theorem collisions (hb : 0 ≤ β) (hb' : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (b:ℝ) ≤ (N:ℝ)^β →
      ∃ a a' : Signal, Model.Admissible N a ∧ Model.Admissible N a' ∧
        record N ((1/2)^b) a = record N ((1/2)^b) a' ∧
        c * N * Real.log N ^ 3 ≤ |triangular N a - triangular N a'| := by
  let α := (1+β)/2
  have ha : 1/2 ≤ α := by unfold α; linarith
  have ha' : α < 1 := by unfold α; linarith
  have hbα : β < α := by unfold α; linarith
  refine ⟨gain α / 2,div_pos (gain_pos ha') (by norm_num),?_⟩
  filter_upwards [parameters ha ha',bit_room hbα] with N h hq
  exact fun b hm => fixed_band h ha' (hq _ b h.left hm)

theorem criterion (bits : ℕ → ℕ) : recovers bits ↔ exponent bits :=
  criterion_of_collisions (fun _ => collisions) bits

end Risk
end

end TriangleMoments
