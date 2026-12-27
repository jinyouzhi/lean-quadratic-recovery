import TriangleMoments.Rate.Collisions
import TriangleMoments.Rate.Minimax

namespace TriangleMoments

/-!
A moving lower edge gives a lower estimate with absolute constants.
No exponent or bit budget has to be fixed as N increases.
-/
noncomputable section
namespace Risk
open Real Filter Finset Moments FixedGrid MomentDistance FourierBand Cancellation
open scoped ENNReal
variable {N L L₀ K K₀ b : ℕ} {t : ℝ}

theorem risk_of_gap (hN : 3 ≤ N) {a c : Signal}
    (h1 : Model.Admissible N a) (h2 : Model.Admissible N c)
    (hr : record N ((1/2)^b) a = record N ((1/2)^b) c)
    (hgap : 2*t ≤ |triangular N a - triangular N c|) : t ≤ risk N b := by
  by_contra! hsmall
  let d := (risk N b + t)/2
  have hd : risk N b < d := by unfold d; linarith
  have hu : d < t := by unfold d; linarith
  have hd' : 0 ≤ d := le_trans ENNReal.toReal_nonneg hd.le
  obtain ⟨E,hE⟩ := near_best hN hd' hd
  have hx := hE a h1
  rw [hr,abs_sub_comm] at hx
  have ht := abs_sub_le (triangular N a) (E (record N ((1/2)^b) c)) (triangular N c)
  linarith only [hgap,ht,hx,hE c h2,hu]

/-- Any contiguous band is allowed. Its length controls the singleton cost,
while its last frequency only needs to stay below the aliasing threshold. -/
theorem block_lower (h : Setup N L₀ K₀ (1/2)) (hl : 20 ≤ Real.log N)
    (hstart : L₀ ≤ L) (hbit : 1024*b < L) (ht : 0 < t)
    (hmass : t ≤ Real.log ((K:ℝ)+1) - Real.log L)
    (hK : 4*K ≤ N) (hcut : 8*L ≤ N) (hc : (Icc L K).card ≤ K₀)
    (hb : 5120 ≤ (N:ℝ)*Real.log N^2*t) :
    (N:ℝ)*Real.log N^2*t/20480 ≤ risk N b := by
  have hN := h.big
  have hL := h.start.trans hstart
  have hLK : L ≤ K := by
    have hh : Real.log L < Real.log ((K:ℝ)+1) := sub_pos.mp (by linarith)
    have hh' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh
    exact Nat.le_of_lt_succ (by exact_mod_cast hh')
  have hLN : L ≤ N := by omega
  have hs : Icc L K ⊆ Icc L K := Subset.rfl
  have hp : 0 < Real.log N := by linarith
  have hsr : (L₀:ℝ) ≤ L := by exact_mod_cast hstart
  let B := (N:ℝ)*Real.log N^2*t/5120
  have hB : 1 ≤ B := by
    unfold B
    linarith only [hb]
  have hd : 2 * B ≤ 4/10*(N:ℝ)*(Real.log N/32)^2*(∑ j ∈ Icc L K,(j:ℝ)⁻¹) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmass.trans (log_mass (by omega) hLK))
      (by positivity : (0:ℝ) ≤ 4/10*(N:ℝ)*(Real.log N/32)^2))
    exact le_of_eq (by unfold B; ring)
  have hroot := h.root.trans (pow_le_pow_left₀ (by positivity) hsr 2)
  have hg := paper_profile (by omega : 4 ≤ N) (by omega : 0 < L) hcut
  have hA : 0 ≤ Real.log N/32 := by positivity
  have hcard : ((Icc L K).card:ℝ)*(4*(Real.log N)^3) ≤ N := by
    apply le_trans _ h.cap
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  obtain ⟨σ,hσ,hre,him,hg'⟩ := gain_exists hN (by omega) hLN hK hs rfl hg hroot
    (h.logpow.trans hsr) (zero_lt_one.trans_le hB) hd
    ((loss_one (x:=(N:ℝ)) (by exact_mod_cast (show 2 ≤ N by omega))).trans_le hB) hcard
  have hx := data_close (by omega : 64 ≤ N) (by omega) hLN hK hs hA tilt_unit hg hσ hre him
  have hm := amp_sum (by omega : 3 ≤ N) hK hs (rfl : Real.log N/32 = _)
  have h0 : 0 ≤ ∑ j ∈ Icc L K, amp N (Real.log N/32) j :=
    sum_nonneg fun j _ => by unfold amp; positivity
  have hq : (2:ℝ)^(-((L:ℝ)/1024)) < (1/2:ℝ)^b := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
    have hb : 1024*(b:ℝ) < L := by exact_mod_cast hbit
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hr : Real.log N ≤ (L:ℝ)/65536 := by linarith only [h.room,hsr]
  have hδ := (raw_total (by omega) hLN h0 hm).trans_lt
    ((total_rate (by omega) hL hr).trans_lt hq)
  obtain ⟨_,_,h1,h2,he,hgap⟩ := same_codes hre him hx (by positivity) hδ
    (zero_le_one.trans hB) hg'
  apply risk_of_gap (by omega) h1 h2 he
  exact (le_of_eq (by unfold B; ring : 2*((N:ℝ)*Real.log N^2*t/20480) = B/2)).trans hgap

theorem moving_lower (h : Setup N L₀ K (1/2)) (hl : 20 ≤ Real.log N)
    (hstart : L₀ ≤ L) (hbit : 1024*b < L) (ht : 1 ≤ t)
    (hmass : t ≤ Real.log ((K:ℝ)+1) - Real.log L) :
    (N:ℝ)*Real.log N^2*t/20480 ≤ risk N b := by
  have hN := h.big
  have hL := h.start.trans hstart
  have hNr : (256:ℝ) ≤ N := by exact_mod_cast hN
  apply block_lower h hl hstart hbit (zero_lt_one.trans_le ht) hmass h.freq
  · have hLK : L ≤ K := by
      have hh : Real.log L < Real.log ((K:ℝ)+1) := sub_pos.mp (by linarith)
      have hh' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh
      exact Nat.le_of_lt_succ (by exact_mod_cast hh')
    have hk := h.eight
    omega
  · rw [Nat.card_Icc]
    omega
  · apply le_trans (b:=(256:ℝ)*20^2*1)
    · norm_num
    gcongr

def firstFrequency (N b : ℕ) := max (leftEdge (1/2) N) (1024*(1+b))
def margin (N b : ℕ) := Real.log ((N:ℝ)/(4*Real.log N^3)) - Real.log (firstFrequency N b)

theorem uniform_lower :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
      (N:ℝ)*Real.log N^2*max 0 (margin N b - 1)/20480 ≤ risk N b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [parameters (le_refl (1/2:ℝ)) (by norm_num),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 20)] with N h hl
  intro b
  change 20 ≤ Real.log N at hl
  by_cases hm : margin N b ≤ 1
  · rw [max_eq_left (by linarith : margin N b - 1 ≤ 0),mul_zero,zero_div]
    exact ENNReal.toReal_nonneg
  rw [max_eq_right (by linarith : 0 ≤ margin N b - 1)]
  have hs : leftEdge (1/2) N ≤ firstFrequency N b := le_max_left _ _
  have hb : 1024*b < firstFrequency N b :=
    lt_of_lt_of_le (by omega) (le_max_right _ (1024*(1+b)))
  have hn := h.big
  have hp : 0 < Real.log N := by linarith
  have hk : (N:ℝ)/(4*Real.log N^3) < (rightEdge N:ℝ)+1 := Nat.lt_floor_add_one _
  have he := Real.log_le_log (by positivity) hk.le
  apply le_trans _ (moving_lower h hl hs hb (le_of_not_ge hm)
    (sub_le_sub he (le_refl (Real.log (firstFrequency N b)))))
  gcongr
  linarith

end Risk
end

end TriangleMoments
