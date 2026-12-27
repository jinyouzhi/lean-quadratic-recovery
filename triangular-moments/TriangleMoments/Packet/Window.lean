import TriangleMoments.Packet.WindowParseval
import TriangleMoments.Packet.WindowSum
import TriangleMoments.Signal.EnergyProfile
import TriangleMoments.Signal.SignsApplyBase

/-! The squared coefficient budget of each packet controls the window
energy for every shift. Only the two pointwise and progression tests
remain as inputs to the final admissibility theorem. -/
noncomputable section
namespace TriangleMoments.Packet
open FourierBand Finset Cancellation

private lemma log_budget {n l b : ℝ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hb : 1 ≤ b)
    (hroot : n ≤ l^2) (hlog : (Real.log n)^4 ≤ l) :
    b*(Real.log n)^2 ≤ 16*(l+b)*(Real.log (2*b))^2 := by
  have hp : 0 < b := by linarith
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*b by linarith)
  have hg := Windows.lo_log2.trans he
  rcases le_total l (b^2) with h|h
  · have hr : n ≤ (2*b)^4 := by
      calc
        _ ≤ (b^2)^2 := hroot.trans (pow_le_pow_left₀ (by linarith) h 2)
        _ = b^4 := by ring
        _ ≤ _ := by gcongr; linarith
    have ht := Real.log_le_log (zero_lt_one.trans_le hn) hr
    rw [Real.log_pow, Nat.cast_ofNat] at ht
    have hh := pow_le_pow_left₀ (Real.log_nonneg hn) ht 2
    calc
      _ ≤ (l+b)*(4*Real.log (2*b))^2 :=
        mul_le_mul (by linarith) hh (sq_nonneg _) (by linarith)
      _ = _ := by ring
  · have h₁ : b*(Real.log n)^2 ≤ l := by
      nlinarith only [sq_nonneg (b-(Real.log n)^2), h, hlog]
    have h₂ : 1 ≤ 16*(Real.log (2*b))^2 := by nlinarith only [hg]
    calc
      _ ≤ l+b := by linarith
      _ ≤ (l+b)*(16*(Real.log (2*b))^2) :=
        le_mul_of_one_le_right (by linarith) h₂
      _ = _ := by ring

private lemma project_packet (N : ℕ) (w : ℤ → ℂ) (p : ℂ →+ ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖)
    (hz : (∑ i ∈ Icc 1 N, w i) = 0)
    (he : ∀ h ∈ Icc 1 N,
      (∑ x ∈ Icc 1 (N+h), ‖∑ j ∈ range h,
        if x-j ∈ Icc 1 N then w (x-j : ℕ) else 0‖^2) ≤
        256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2)
    (hgood : GoodAP N (fun i => p (w i))) :
    Model.Admissible N (fun i => p (w i)) := by
  refine ⟨hgood.1, ?_, hgood.2, ?_⟩
  · rw [← map_sum, hz, map_zero]
  · intro h hh
    refine le_trans ?_ (he h hh)
    refine sum_le_sum fun x _ => ?_
    have hh' := hp (∑ j ∈ range h, if x-j ∈ Icc 1 N then w (x-j : ℕ) else 0)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    simpa only [map_sum, apply_ite p, map_zero] using hh'

variable {N L K h : ℕ} {A : ℝ} {g : ℤ → ℝ} {B : Finset ℕ} {σ : ℕ → ℝ}

theorem window_budget (hL : 1 ≤ L) (hLN : L ≤ N)
    (hpos : ∀ H ∈ B, L ≤ H)
    (hsep : ∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J)
    (hA : 0 ≤ A) (hA' : A ≤ Real.log N/96)
    (hsq : ∀ H ∈ B, (∑ l ∈ band H, (σ l)^2) ≤ 288*(H:ℝ))
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hh : 1 ≤ h) (hu : h ≤ N) :
    128*(N:ℝ)*(∑ l ∈ B.biUnion band,
      (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 * (σ l)^2) ≤
      256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 := by
  let b := (N:ℝ)/h
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hL.trans hLN
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 1 ≤ b := by
    rw [show b = (N:ℝ)/h from rfl, le_div_iff₀ hp, one_mul]
    exact_mod_cast hu
  have hd : 0 < (L:ℝ)+b := by linarith
  have he : 576*A^2*N ≤ (h:ℝ)*((L:ℝ)+b)*(Real.log (2*b))^2 := by
    calc
      _ ≤ 576*(Real.log N/96)^2*N := by gcongr
      _ = (h:ℝ)*(b*(Real.log N)^2)/16 := by
        unfold b
        field_simp
        ring
      _ ≤ (h:ℝ)*(16*((L:ℝ)+b)*(Real.log (2*b))^2)/16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (log_budget hn hl hb hroot hlog) hp.le) (by norm_num)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (window_sum (by omega) hh hL hpos hsep A hsq)
    (by positivity : (0:ℝ) ≤ 128*N)).trans
  rw [mul_div_assoc (2:ℝ) N h]
  change 128*(N:ℝ)*(1152*A^2*N*(1/((L:ℝ)+b))) ≤
      256*(h:ℝ)*N*(Real.log (2*b))^2
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)]

/-- Any packet combination with the prescribed energy on each block,
satisfying the pointwise and progression tests, is fully admissible. -/
theorem packet_admissible (hN : 128 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N)
    (hK : 4*K ≤ N) (hs : B.biUnion band ⊆ Icc L K)
    (hpos : ∀ H ∈ B, L ≤ H)
    (hsep : ∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J)
    (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096)
    (hg : Profile g N (radius N L) (L/18))
    (hsq : ∀ H ∈ B, (∑ l ∈ band H, (σ l)^2) ≤ 288*(H:ℝ))
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hgoodRe : GoodAP N (aRe N A tilt g (B.biUnion band) σ))
    (hgoodIm : GoodAP N (aIm N A tilt g (B.biUnion band) σ)) :
    Model.Admissible N (aRe N A tilt g (B.biUnion band) σ) ∧
      Model.Admissible N (aIm N A tilt g (B.biUnion band) σ) := by
  let s := B.biUnion band
  have he (h : ℕ) (hh : h ∈ Icc 1 N) :
      (∑ x ∈ Icc 1 (N+h), ‖∑ j ∈ range h,
        if x-j ∈ Icc 1 N then signal N A tilt g s σ (x-j : ℕ) else 0‖^2) ≤
        256*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 := by
    obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp hh
    simp_rw [complex_window hg]
    apply (weighted_parseval (by omega) (by omega) hK hs hA tilt_unit (profile_abs hg)
      (profile_lip hL hLN hg) h hh₁ hh₂ σ).trans
    exact window_budget (by omega) hLN hpos hsep hA (by linarith only [hA,hA'])
      hsq hroot hlog hh₁ hh₂
  exact ⟨project_packet N (signal N A tilt g s σ) Complex.reAddGroupHom Complex.abs_re_le_norm
      (complex_zero_sum hg) he hgoodRe,
    project_packet N (signal N A tilt g s σ) Complex.imAddGroupHom Complex.abs_im_le_norm
      (complex_zero_sum hg) he hgoodIm⟩

end TriangleMoments.Packet
end
