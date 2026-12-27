import TriangleMoments.Signal.SignsApplyBase

namespace TriangleMoments

noncomputable section
namespace FourierBand.Probe
open Finset

variable {s : Finset ℕ} {g : ℤ → ℝ} {N K : ℕ} {A : ℝ} {τ : ℂ}

def component (b : Bool) : ℂ →ₗ[ℝ] ℝ :=
  if b then Complex.reLm else Complex.imLm

def entry (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (q : Bool × Row) (l : ℕ) :=
  component q.1 (∑ i ∈ marks q.2, atom N A τ g l i)

theorem readout (N : ℕ) (A : ℝ) (τ : ℂ) (g : ℤ → ℝ) (s : Finset ℕ)
    (σ : ℕ → ℝ) (b : Bool) (q : Row) :
    (∑ l ∈ s, entry N A τ g (b,q) l * σ l) =
      ∑ i ∈ marks q, component b (signal N A τ g s σ i) := by
  rw [← map_sum]
  simp only [signal]
  rw [sum_comm (s:=marks q) (t:=s),map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, mul_comm _ (σ l:ℂ),← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem entry_sq (b : Bool) (q : Row) :
    (∑ l ∈ s, (entry N A τ g (b,q) l)^2) ≤
      ∑ l ∈ s, ‖∑ i ∈ marks q, atom N A τ g l i‖^2 := by
  refine sum_le_sum fun l _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  cases b
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

theorem bound_pos (hN : 3 ≤ N) (q : Bool × Row) : 0 < bound N q.2 := by
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rcases q with ⟨_,i|⟨d,r,l,v⟩⟩ <;> simp only [bound] <;> positivity

theorem energy (hN : 3 ≤ N) (hA : A = Real.log N / 32)
    (hK : (K:ℝ)*(4*(Real.log N)^3) ≤ N)
    (hP : ∀ {I : Finset ℕ}, I ⊆ Icc 1 N →
      (∑ l ∈ s, ‖∑ i ∈ I, atom N A τ g l i‖^2) ≤ 128*A^2*I.card)
    (hS : ∀ i : ℕ, (∑ l ∈ s, ‖atom N A τ g l i‖^2) ≤ 64*A^2*K/N)
    (q : Bool × Row) (hq : q ∈ both N) :
    2*(20*Real.log N)*(∑ j ∈ s, (entry N A τ g q j)^2) ≤ (bound N q.2)^2 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hln := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  rcases q with ⟨b,i|⟨d,r,l,v⟩⟩
  · have hh := entry_sq (N:=N) (A:=A) (τ:=τ) (g:=g) (s:=s) b (.inl i)
    simp only [marks,sum_singleton] at hh
    refine (mul_le_mul_of_nonneg_left (hh.trans (hS i)) (by positivity :
      0 ≤ 2*(20*Real.log N))).trans ?_
    simp only [bound,one_pow,hA]
    calc
      _ = 5*((K:ℝ)*(4*(Real.log N)^3)) / (8*N) := by ring
      _ ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith only [hK,hN']
  · simp only [both,rows,mem_product,inr_mem_disjSum,mem_Icc,mem_range] at hq
    have hd : 1 ≤ d := by tauto
    have hi : marks (.inr (d,r,l,v)) ⊆ Icc 1 N := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hh := (entry_sq b (.inr (d,r,l,v))).trans (hP hi)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(20*Real.log N))).trans ?_
    have hp : 0 ≤ 1+((Icc l v).card:ℝ)/d := by positivity
    have h1 : 1/2 ≤ Real.log N :=
      Windows.lo_log2.trans (Real.log_le_log (by norm_num) (by
        exact_mod_cast (show 2 ≤ N by omega)))
    have hp' : 0 ≤ (Real.log N)^3 := by positivity
    have hℓ := mul_le_mul_of_nonneg_right h1 (mul_nonneg hp hp')
    rw [hA]
    change _ ≤ (256 * Real.sqrt (1 + ((Icc l v).card:ℝ)/d) * (Real.log N)^2)^2
    rw [mul_pow,mul_pow,Real.sq_sqrt hp]
    linarith only [mul_le_mul_of_nonneg_right (size_progression hd r l v) hp',
      mul_nonneg hp hp', hℓ]

end FourierBand.Probe
end

end TriangleMoments
