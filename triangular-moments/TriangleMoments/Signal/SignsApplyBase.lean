import TriangleMoments.Signal.BandBase
import TriangleMoments.Tools.Signs

namespace TriangleMoments

noncomputable section
namespace FourierBand
open Finset

/-- The entry and progression conditions of Model.Admissible. -/
def GoodAP (N : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧
  ∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
    let J := Icc l v
    |∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
      256*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2

namespace Probe

abbrev Row := ℕ ⊕ (ℕ × ℕ × ℕ × ℕ)

def rows (N : ℕ) : Finset Row :=
  (Icc 1 N).disjSum (Icc 1 N ×ˢ range N ×ˢ Icc 1 N ×ˢ Icc 1 N)

def both (N : ℕ) : Finset (Bool × Row) := univ ×ˢ rows N

def marks : Row → Finset ℕ
  | .inl i => {i}
  | .inr (d,r,l,v) => (Icc l v).filter fun j => j % d = r

def bound (N : ℕ) : Row → ℝ
  | .inl _ => 1
  | .inr (d,_,l,v) => 256 * Real.sqrt (1+((Icc l v).card:ℝ)/d) * (Real.log N)^2

theorem card_both {N : ℕ} (hN : 3 ≤ N) : ((both N).card:ℝ) ≤ 16*(N:ℝ)^4 := by
  have hn : N ≤ N^4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 1 ≤ 4)
  have hn' : (N:ℝ) ≤ (N:ℝ)^4 := by exact_mod_cast hn
  simp [both,rows,card_product,card_disjSum]
  linarith only [hn',Nat.cast_nonneg (α:=ℝ) N]

theorem size_progression {d : ℕ} (hd : 1 ≤ d) (r l v : ℕ) :
    ((marks (.inr (d,r,l,v))).card:ℝ) ≤ 2*(1 + ((Icc l v).card:ℝ)/d) := by
  let J := marks (.inr (d,r,l,v))
  have hc : J.card ≤ (Icc (l/d) (v/d)).card := by
    apply card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right hx₁, Nat.div_le_div_right hx₂⟩
    · intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have eq := Nat.mod_add_div x d
      change x/d = y/d at he
      rw [he,hx',← hy'] at eq
      exact eq.symm.trans (Nat.mod_add_div y d)
  have hz : J.card * d ≤ 2*(d+(Icc l v).card) := by
    by_cases h : l ≤ v
    · have hq : l/d ≤ v/d := Nat.div_le_div_right h
      have he : (Icc (l/d) (v/d)).card + l/d = v/d+1 := by rw [Nat.card_Icc]; omega
      have hx := congrArg (· * d) he
      simp only [Nat.add_mul,Nat.one_mul] at hx
      have hy := Nat.mul_le_mul_right d hc
      have ha := Nat.div_mul_le_self v d
      have hb := Nat.mod_add_div l d
      rw [Nat.mul_comm d] at hb
      have hr := Nat.mod_lt l hd
      rw [Nat.card_Icc]
      omega
    · have he : J = ∅ := by simp [J,marks,Icc_eq_empty_of_lt (lt_of_not_ge h)]
      rw [he,card_empty,zero_mul]
      omega
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  change (J.card:ℝ) ≤ _
  have ht : (J.card:ℝ)*d ≤ 2*(d+((Icc l v).card:ℝ)) := by exact_mod_cast hz
  field_simp
  linarith only [ht]

theorem good_of_bounds {N : ℕ} (a : ℕ → ℝ)
    (ha : ∀ q ∈ rows N, |∑ j ∈ marks q, a j| ≤ bound N q) : GoodAP N a := by
  constructor
  · intro i hi
    simpa [marks,bound] using ha (.inl i) (inl_mem_disjSum.mpr hi)
  · intro d r l v hd hd' hr hl hlv hv
    have hdN : d ≤ N := by nlinarith
    have h : Sum.inr (d,r,l,v) ∈ rows N := by
      simp only [rows,inr_mem_disjSum,mem_product,mem_Icc,mem_range]
      omega
    exact ha _ h

end Probe
end FourierBand
end

end TriangleMoments
