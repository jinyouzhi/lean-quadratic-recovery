import TriangleMoments.Observation

/-! The admissible set absorbs every balanced signal in finite dimension.
The proof uses a single ℓ¹ bound, uniform over all tests and window lengths. -/
noncomputable section
namespace TriangleMoments.Model
open Filter Finset Moments FixedGrid Windows
open scoped Topology

variable {N : ℕ} {a : Signal}

private lemma sub_sum_le (hs : (∑ i ∈ Icc 1 N, |a i|) ≤ 1)
    {s : Finset ℕ} (ht : s ⊆ Icc 1 N) : |∑ i ∈ s, a i| ≤ 1 :=
  (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans hs)

/-- The balanced unit ball for the sum of absolute values lies in the model. -/
theorem admissible_of_sum_abs_le_one (hN : 3 ≤ N)
    (hz : ∑ i ∈ Icc 1 N, a i = 0) (hs : (∑ i ∈ Icc 1 N, |a i|) ≤ 1) :
    Admissible N a := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (2:ℝ) ≤ N := by linarith
  refine ⟨?_, hz, ?_, ?_⟩
  · intro i hi
    exact (single_le_sum (f:=fun j => |a j|) (fun _ _ => abs_nonneg _) hi).trans hs
  · intro d r l v _ _ _ hl _ hv
    apply (sub_sum_le hs (s:=(Icc l v).filter fun i => i % d = r) ?_).trans
    · have hlog := lo_log2.trans (Real.log_le_log (by norm_num) h₂)
      have hroot : 1 ≤ Real.sqrt (1 + ((Icc l v).card:ℝ) / d) :=
        Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
      apply le_trans (b:=(256:ℝ)*1*(1/2)^2)
      · norm_num
      · gcongr
    · exact (filter_subset _ _).trans (Icc_subset_Icc hl hv)
  · intro h hh
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    have hp : (1:ℝ) ≤ h := by exact_mod_cast h₁
    have hu : (h:ℝ) ≤ N := by exact_mod_cast h₂
    have hlog : 1/2 ≤ Real.log (2*(N:ℝ)/h) := by
      refine lo_log2.trans (Real.log_le_log (by norm_num) ?_)
      rw [le_div_iff₀ (by linarith : 0 < (h:ℝ))]
      linarith
    simp_rw [tile_D]
    calc
      _ ≤ ∑ _x ∈ Icc 1 (N+h), (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        have he : Ioc (x-h) (min x N) ⊆ Icc 1 N := by
          intro i hi
          obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
          exact mem_Icc.mpr ⟨by omega,hb.trans (min_le_right x N)⟩
        rw [←sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (sub_sum_le hs he)
      _ ≤ (256:ℝ)*1*N*(1/2)^2 := by
        simp only [sum_const, Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,Nat.cast_add]
        linarith
      _ ≤ _ := by gcongr

/-- One balanced signal, without any prior size or regularity hypothesis,
belongs to the model after scaling by the square root of a fine enough grid. -/
theorem eventually_admissible (hN : 3 ≤ N) (hz : ∑ i ∈ Icc 1 N, a i = 0) :
    ∀ᶠ b : ℕ in atTop, Admissible N (scale (Real.sqrt ((1/2:ℝ)^b)) a) := by
  have ht : Tendsto (fun b : ℕ => (1/2:ℝ)^b) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun b : ℕ => Real.sqrt ((1/2:ℝ)^b) * ∑ i ∈ Icc 1 N, |a i|)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul] using ht.sqrt.mul_const (∑ i ∈ Icc 1 N, |a i|)
  filter_upwards [hu.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with b hb
  apply admissible_of_sum_abs_le_one hN
  · simp only [scale,←mul_sum,hz,mul_zero]
  · simp only [scale,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),←mul_sum]
    exact le_of_lt hb

end TriangleMoments.Model
end
