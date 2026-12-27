import TriangleMoments.Packet.ScalesPowers

/-! The total gain for a family stopped at the logarithmic cutoff, or
for a singleton above the cutoff with reduced amplitude. -/
noncomputable section
namespace TriangleMoments.Packet
open Risk Finset

variable {N b L k : ℕ}

theorem early_gain (hn : (2:ℝ)^27 ≤ N) (hl : 20 ≤ Real.log N)
    (hp : Real.log N ^ 4 ≤ (N:ℝ)^((1:ℝ)/8)) (hk : 1 ≤ k)
    (hstop : (N:ℝ) < 4^k * ((packetFloor N b:ℝ) * Real.log N ^ 2)) :
    4 ≤ (N:ℝ)*(Real.log N/4096)^2*k ∧
    Fine.rate N b ≤ 2^42*((N:ℝ)*(Real.log N/4096)^2*k) := by
  have h1 : 1 < (N:ℝ) := by linarith
  have h2 : 0 < Real.log N := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · apply le_trans (b:=(2:ℝ)^27*(20/4096)^2*1)
    · norm_num
    gcongr
  have hw := logarithmic_width h1 hl hp hk hstop
  have ht := (width_comparison h1 hl).2
  have hr := Real.log_nonneg (le_add_of_nonneg_right (Fine.ratio_nonneg N b) :
    (1:ℝ) ≤ 1+Fine.ratio N b)
  unfold Fine.rate
  calc
    _ ≤ (N:ℝ)*(4*Real.log N^2)*(20*k) := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ (N:ℝ)*Real.log N^2*k by positivity]

theorem late_gain (hn : (2:ℝ)^27 ≤ N) (hl : 20 ≤ Real.log N)
    (hL : L = 10*(1+b)) (hLN : L ≤ N)
    (hlarge : (N:ℝ) < (L:ℝ)*Real.log N ^ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.log N/4096 ∧ A*Real.sqrt L ≤ Real.sqrt N/4096 ∧
      4 ≤ (N:ℝ)*A^2 ∧ Fine.rate N b ≤ 2^42*((N:ℝ)*A^2) := by
  have h0 : 0 < (N:ℝ) := by linarith
  have h1 : 1 < (N:ℝ) := by linarith
  have h2 : 0 < Real.log N := by linarith
  have h3 : 0 < L := by omega
  have h4 : 0 < (L:ℝ) := by positivity
  have hL' : (L:ℝ) = 10*(1+(b:ℝ)) := by exact_mod_cast hL
  have hL'' : (L:ℝ) ≤ N := by exact_mod_cast hLN
  let A := Real.sqrt N / Real.sqrt L / 4096
  have ha : 0 ≤ A := by unfold A; positivity
  have he : A^2 = (N:ℝ)/L/4096^2 := by
    unfold A
    rw [div_pow,div_pow,Real.sq_sqrt h0.le,Real.sq_sqrt h4.le]
  refine ⟨A,ha,?_,?_,?_,?_⟩
  · apply (sq_le_sq₀ ha (by positivity)).mp
    rw [he, div_pow]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ h4).mpr (by rw [mul_comm]; exact hlarge.le)) (by norm_num)
  · unfold A
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  · rw [he]
    have hratio := (one_le_div h4).mpr hL''
    apply le_trans (b:=(2:ℝ)^27*(1/4096^2))
    · norm_num
    gcongr
  · have ht : 0 < Fine.transition N :=
      lt_of_lt_of_le (by positivity) (width_comparison h1 hl).1
    have hq := Fine.ratio_nonneg N b
    have hu : Real.log (1+Fine.ratio N b) ≤ Fine.ratio N b := by
      simpa only [add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (show 0 < 1+Fine.ratio N b by positivity)
    unfold Fine.rate
    rw [he]
    calc
      _ ≤ (N:ℝ)*Fine.transition N*Fine.ratio N b :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 10*((N:ℝ)*((N:ℝ)/L)) := by
        rw [Fine.ratio, hL']
        field_simp
      _ ≤ _ := by
        linarith only [show 0 ≤ (N:ℝ)*((N:ℝ)/L) by positivity]

end TriangleMoments.Packet
end
