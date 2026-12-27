import TriangleMoments.Estimator.Upper

namespace TriangleMoments

/-! A uniform worst-case error o(N log^3 N). Expressing the exponent
condition through eventual inequalities includes unbounded bit exponents. -/
noncomputable section
namespace Risk
open Filter Moments FixedGrid Real

def recovers (bits : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ E : Codes → ℝ,
    ∀ a : Signal, Model.Admissible N a →
    |E (record N ((1/2)^(bits N)) a) - triangular N a| ≤ ε * N * Real.log N ^ 3

def high (bits : ℕ → ℕ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ᶠ N : ℕ in atTop, (N:ℝ)^β < (bits N:ℝ)

def exponent (bits : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    1-η ≤ Real.log (1+(bits N:ℝ)) / Real.log N

theorem equivalence (bits : ℕ → ℕ) : high bits ↔ exponent bits := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · intro h η hη
    let β := max 0 (1-η)
    filter_upwards [h β (le_max_left ..) (by unfold β; exact max_lt (by norm_num) (by linarith)),
      ht.eventually (eventually_gt_atTop 1)] with N hN hn
    have hp := Real.log_pos hn
    have h0 : (0:ℝ) < N := by linarith
    rw [le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_right (show 1-η ≤ β from le_max_right _ _) hp.le).trans
    rw [← Real.log_rpow h0]
    exact Real.log_le_log (by positivity) (by linarith)
  intro h β hβ hb
  let η := (1-β)/2
  have hη : 0 < η := by unfold η;linarith
  filter_upwards [h η hη,ht.eventually (eventually_gt_atTop 1),
    ht.eventually ((tendsto_rpow_atTop hη).eventually (eventually_gt_atTop 2))] with N hN hn hh
  have hp := Real.log_pos hn
  have h0 : (0:ℝ) < N := by linarith
  have he := (le_div_iff₀ hp).mp hN
  rw [show 1-η = β+η by unfold η;ring,← Real.log_rpow h0,Real.log_le_log_iff
    (by positivity) (by positivity),Real.rpow_add h0] at he
  have hf := Real.one_le_rpow hn.le hβ
  change 2 < (N:ℝ)^η at hh
  linarith only [he,hf,mul_lt_mul_of_pos_left hh (show 0 < (N:ℝ)^β by positivity)]

theorem upper_rate {bits : ℕ → ℕ} (he : exponent bits) : recovers bits := by
  intro ε hε
  let η := ε / 524288
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [he η hη, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (2/η)),eventually_ge_atTop (3:ℕ)] with N hb hlog hn
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hpos : 0 < Real.log N := Real.log_pos (by linarith)
  change 2/η ≤ Real.log N at hlog
  rw [div_le_iff₀ hη] at hlog
  have hr : (N:ℝ)/(1+(bits N:ℝ)) ≤ (N:ℝ)^η := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_div hn0.ne'
      (by positivity),Real.log_rpow hn0]
    linarith only [(le_div_iff₀ hpos).mp hb]
  have hL := Real.one_le_rpow (show 1 ≤ (N:ℝ) by linarith) hη.le
  have hv : factor N (bits N) ≤ 2*η*Real.log N := by
    unfold factor
    have h1 := Real.log_le_log (show 0 < 1+(N:ℝ)/(1+bits N) by positivity)
      (show 1+(N:ℝ)/(1+bits N) ≤ 2*(N:ℝ)^η by linarith only [hr,hL])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hn0] at h1
    linarith only [Windows.hi_log2,h1,hlog]
  have hu : Real.log (2*N) ≤ 2*Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ (N:ℝ) by linarith)]
  obtain ⟨E,hE⟩ := estimator hn (bits N)
  refine ⟨E,fun a ha => (hE a ha).trans ?_⟩
  unfold upper
  calc
    _ ≤ 65536*(N:ℝ)*(2*Real.log N)^2*(2*η*Real.log N) := by
      apply (mul_le_mul_of_nonneg_left hv (by positivity :
        (0:ℝ) ≤ 65536*(N:ℝ)*Real.log (2*N)^2)).trans
      have hz := Real.log_nonneg (show (1:ℝ) ≤ 2*N by linarith)
      gcongr
    _ = _ := by unfold η;ring

theorem criterion_of_collisions
    (hh : ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, (b:ℝ) ≤ (N:ℝ)^β →
        ∃ a a' : Signal, Model.Admissible N a ∧ Model.Admissible N a' ∧
          record N ((1/2)^b) a = record N ((1/2)^b) a' ∧
          c * N * Real.log N ^ 3 ≤ |triangular N a - triangular N a'|) (bits : ℕ → ℕ) :
    recovers bits ↔ exponent bits := by
  refine ⟨?_,upper_rate⟩
  intro h
  apply (equivalence bits).mp
  intro β hβ hb
  obtain ⟨c,hc,hgap⟩ := hh β hβ hb
  filter_upwards [h (c/4) (by positivity),hgap,eventually_ge_atTop (3:ℕ)] with N he hg hn
  obtain ⟨E,hE⟩ := he
  by_contra! hsmall
  obtain ⟨a,b,ha,hb',hr,hd⟩ := hg _ hsmall
  have hx := hE a ha
  rw [hr,abs_sub_comm] at hx
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h0 : (0:ℝ) < c*N*Real.log N ^ 3 := by positivity
  have hu := abs_sub_le (triangular N a) (E (record N ((1/2)^(bits N)) b)) (triangular N b)
  linarith only [hd,hu,hx,hE b hb',h0]

end Risk
end

end TriangleMoments
