import TriangleMoments.Packet.PointWave

/-! The real triangular spectral weights describe a mean of two translated squares. -/
noncomputable section
namespace TriangleMoments.Packet.Wave
open Finset FourierBand Cancellation
open scoped ComplexConjugate
variable {N H : ℕ}

def scale (N H : ℕ) (A : ℝ) := A * Real.sqrt N / ((H:ℝ)^2 * Real.sqrt H)

def blend (N H : ℕ) (ε : ℕ → ℝ) (x : ℤ) :=
  ∑ j ∈ nodes H, (ε j : ℂ) * pair N H x j

private lemma triangle_sum (hH : 1 ≤ H) (f : ℕ → ℂ) :
    (∑ l ∈ band H, (triangle H l : ℂ) * f l) =
      ∑ u ∈ range H, ∑ v ∈ range H, f (H+u+v) := by
  simp only [triangle,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hb : H+u+v ∈ band H := by
    simp only [mem_range] at hu hv
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [sum_eq_single_of_mem _ hb]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]

private lemma expand_P (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x : ℤ) (j : ℕ) :
    P N H s x j = ∑ l ∈ band H, (triangle H l : ℂ) * F N H s x j l := by
  rw [triangle_sum hH,P,D,sq,sum_mul_sum]
  simp only [mul_sum,F_add,mul_assoc]

theorem expand_pair (hH : 1 ≤ H) (N : ℕ) (x : ℤ) (j : ℕ) :
    pair N H x j = ∑ l ∈ band H, (triangle H l : ℂ) * tone N l x *
      ((tone (8*H) l j).re : ℂ) := by
  rw [pair,expand_P hH,expand_P hH,←sum_add_distrib,sum_div]
  refine sum_congr rfl fun l _ => ?_
  have hs (z : ℂ) : z + conj z = 2 * (z.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  simp only [F,χ, ite_true, Bool.false_eq_true, ite_false]
  rw [←mul_add,←mul_add,hs]
  ring

private lemma amp_row {l : ℕ} (hH : 1 ≤ H) (hl : l ∈ band H)
    (N : ℕ) (A : ℝ) (j : ℕ) :
    amp N A l * row H l j = scale N H A * triangle H l * (tone (8*H) l j).re := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (hH.trans (mem_Icc.mp hl).1)
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  unfold amp row scale
  field_simp

theorem primitive_eq (hH : 1 ≤ H) (N : ℕ) (A : ℝ) (τ : ℂ)
    (g : ℤ → ℝ) (ε : ℕ → ℝ) (x : ℤ) :
    primitive N A τ g (band H) (coeff H ε) x =
      τ * (scale N H A : ℂ) * ((g x : ℂ) * blend N H ε x) := by
  simp only [primitive,coeff,Complex.ofReal_sum,mul_sum,blend,expand_pair hH]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l hl => sum_congr rfl fun j _ => ?_
  have hh := congrArg Complex.ofReal (amp_row hH hl N A j)
  simp only [Complex.ofReal_mul] at hh
  rw [carrier,Complex.ofReal_mul]
  calc
    _ = τ * (g x:ℂ) * tone N l x * ((amp N A l:ℂ) * row H l j) * ε j := by ring
    _ = _ := by rw [hh]; ring

end TriangleMoments.Packet.Wave
end
