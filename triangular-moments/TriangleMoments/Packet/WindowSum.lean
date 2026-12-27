import TriangleMoments.Packet.Base

/-! Telescoping block energy. For b=N/h the response at frequency l,
divided by its index, is at most both 1/H and 1/b on a block [H,3H).
Multiply these two estimates in the proportions 1:1 and 3:1. The result
integrates over [H,3H] and telescopes over disjoint packets. -/
noncomputable section
namespace TriangleMoments.Packet
open FourierBand Finset Cancellation
variable {N L H l h : ℕ} {B : Finset ℕ} {σ : ℕ → ℝ}

private lemma window_term (hN : 0 < N) (hh : 1 ≤ h)
    (hH : 1 ≤ H) (hl : H ≤ l) (A : ℝ) :
    (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 ≤
      8*A^2*N / (((H:ℝ)+N/(h:ℝ))*(3*(H:ℝ)+N/(h:ℝ))) := by
  let b := (N:ℝ)/h
  let m := min 1 ((l:ℝ)*h/N)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hn : (0:ℝ) < N := by positivity
  have hb : 0 < b := by unfold b; positivity
  have hℓ : (0:ℝ) < l := by exact_mod_cast hH.trans hl
  have hm : 0 ≤ m := by unfold m; positivity
  have hx : m*H ≤ (l:ℝ) :=
    (mul_le_of_le_one_left (Nat.cast_nonneg H) (min_le_left _ _)).trans (by exact_mod_cast hl)
  have hy : m*b ≤ (l:ℝ) := by
    calc
      _ ≤ ((l:ℝ)*h/N)*b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ = _ := by unfold b; field_simp
  have hx' : m*(H+b) ≤ 2*l := by linarith only [hx,hy]
  have hy' : m*(3*H+b) ≤ 4*l := by linarith only [hx,hy]
  have hz : m^2/(l:ℝ)^2 ≤ 8 / (((H:ℝ)+b)*(3*(H:ℝ)+b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul hx' hy' (by positivity) (by positivity)]
  calc
    _ = A^2*N*(m^2/(l:ℝ)^2) := by
      rw [amp, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      unfold m
      ring
    _ ≤ A^2*N*(8 / (((H:ℝ)+b)*(3*(H:ℝ)+b))) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by unfold b; ring

private lemma window_block (hN : 0 < N) (hh : 1 ≤ h)
    (hH : 1 ≤ H) (A : ℝ) (hsq : (∑ l ∈ band H, (σ l)^2) ≤ 288*(H:ℝ)) :
    (∑ l ∈ band H, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 * (σ l)^2) ≤
      1152*A^2*N * (1/((H:ℝ)+N/(h:ℝ)) - 1/(3*(H:ℝ)+N/(h:ℝ))) := by
  let b := (N:ℝ)/h
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hb : 0 < b := by unfold b; positivity
  let U := 8*A^2*N / (((H:ℝ)+b)*(3*(H:ℝ)+b))
  calc
    _ ≤ ∑ l ∈ band H, U * (σ l)^2 := by
      exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
        (window_term hN hh hH (mem_Icc.mp hl).1 A) (sq_nonneg _)
    _ ≤ U*(288*(H:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsq (by unfold U; positivity)
    _ = 1152*A^2*N * (1/((H:ℝ)+b) - 1/(3*(H:ℝ)+b)) := by
      unfold U
      field_simp
      ring
    _ = _ := rfl

/-- A discrete integral estimate for arbitrary real coefficients with
a quadratic budget on each separated block. -/
theorem window_sum (hN : 0 < N) (hh : 1 ≤ h) (hL : 1 ≤ L)
    (hpos : ∀ H ∈ B, L ≤ H)
    (hsep : ∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J) (A : ℝ)
    (hsq : ∀ H ∈ B, (∑ l ∈ band H, (σ l)^2) ≤ 288*(H:ℝ)) :
    (∑ l ∈ B.biUnion band, (amp N A l)^2 * (min 1 ((l:ℝ)*h/N))^2 * (σ l)^2) ≤
      1152*A^2*N * (1/((L:ℝ)+N/(h:ℝ))) := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  induction B using induction_on_min generalizing L with
  | empty =>
    rw [biUnion_empty, sum_empty]
    positivity
  | insert H B hmin ih =>
    have hH := hL.trans (hpos H (mem_insert_self _ _))
    have hnext (J : ℕ) (hJ : J ∈ B) : 4*H ≤ J :=
      hsep H (mem_insert_self _ _) J (mem_insert_of_mem hJ) (hmin J hJ)
    have hdis : Disjoint (band H) (B.biUnion band) := by
      rw [disjoint_left]
      intro l hl hl'
      obtain ⟨J,hJ,hJl⟩ := mem_biUnion.mp hl'
      have := hnext J hJ
      have hh1 := (mem_Icc.mp hl).2
      have hh2 := (mem_Icc.mp hJl).1
      omega
    rw [biUnion_insert, sum_union hdis]
    have hi := ih (L:=3*H) (by omega) (fun J hJ => by have := hnext J hJ; omega)
      (fun I hI J hJ => hsep I (mem_insert_of_mem hI) J (mem_insert_of_mem hJ))
      (fun J hJ => hsq J (mem_insert_of_mem hJ))
    push_cast at hi
    apply (add_le_add (window_block hN hh hH A (hsq H (mem_insert_self _ _))) hi).trans
    have hp' : (L:ℝ)+N/(h:ℝ) ≤ (H:ℝ)+N/(h:ℝ) :=
      add_le_add_left (by exact_mod_cast hpos H (mem_insert_self _ _)) _
    have hr := one_div_le_one_div_of_le (by positivity) hp'
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1152*A^2*N)]

end TriangleMoments.Packet
end
