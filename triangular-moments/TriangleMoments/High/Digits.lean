import TriangleMoments.Tools.Rounding

/-! Simultaneous prescription of doubling defects for positive and negative
arguments. The ratio between successive scales need not be an integer. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open FixedGrid

private def doublingDefect (x ε : ℝ) : Prop :=
  (rnd (2*x):ℝ) - 2*(rnd x:ℝ) = ε ∧ (rnd (-(2*x)):ℝ) - 2*(rnd (-x):ℝ) = -ε

private lemma interior_round {x : ℝ} (z : ℤ)
    (hl : (z:ℝ)-1/2 < x) (hu : x < (z:ℝ)+1/2) :
    (rnd x:ℝ) = (z:ℝ) ∧ (rnd (-x):ℝ) = -(z:ℝ) := by
  have h : rnd x = z := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have h' : rnd (-x) = -z :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩
  rw [h,h',Int.cast_neg]
  exact ⟨rfl,rfl⟩

/-- Residues in [5/16,7/16] and [9/16,11/16] give opposite defects.
The doubled argument rounds to the same odd integer in both intervals. -/
private lemma digit_defect {x ε : ℝ} (j : ℕ) (hε : |ε| = 1)
    (hl : (j:ℝ) + (7/16-ε/8) ≤ x) (hu : x ≤ (j:ℝ) + (7/16-ε/8) + 1/8) :
    doublingDefect x ε := by
  obtain ⟨hm,hp⟩ := abs_le.mp hε.le
  obtain ⟨h₂,h₂'⟩ := interior_round (x:=2*x) (2*(j:ℤ)+1)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold doublingDefect
  rw [h₂,h₂']
  rcases le_total 0 ε with he|he
  · rw [abs_of_nonneg he] at hε
    obtain ⟨h,h'⟩ := interior_round (x:=x) (j:ℤ)
      (by push_cast; linarith) (by push_cast; linarith)
    rw [h,h']
    push_cast
    constructor <;> linarith
  rw [abs_of_nonpos he] at hε
  obtain ⟨h,h'⟩ := interior_round (x:=x) ((j:ℤ)+1)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [h,h']
  push_cast
  constructor <;> linarith

/-- The dilate of a width-1/8 interval contains a full unit interval. -/
private lemma fit_unit {a b x : ℝ} (hb : 16 ≤ b) (ha : 0 ≤ a)
    (hl : (⌈b*a⌉₊:ℝ) ≤ x) (hu : x ≤ (⌈b*a⌉₊:ℝ)+1) :
    a ≤ x*b⁻¹ ∧ x*b⁻¹ ≤ a+1/8 := by
  have hb' : 0 < b := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ hb',div_le_iff₀ hb']
  have h₁ := Nat.le_ceil (b*a)
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg hb'.le ha)
  constructor <;> linarith

private lemma fit_digits {b : ℝ} (hb : 16 ≤ b) (σ : ℕ → ℝ) (hσ : ∀ s, |σ s| = 1)
    (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ m : ℕ, a ≤ (m:ℝ)*(b⁻¹)^(k+1) ∧ (m:ℝ)*(b⁻¹)^(k+1) ≤ a+1/8 ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ k → doublingDefect ((m:ℝ)*(b⁻¹)^s) (σ s) := by
  induction k generalizing a with
  | zero =>
    have h := fit_unit hb ha le_rfl (le_add_of_nonneg_right zero_le_one)
    exact ⟨⌈b*a⌉₊,by simpa using h.1,by simpa using h.2,fun s hs hs' => by omega⟩
  | succ k ih =>
    let j := ⌈b*a⌉₊
    let c := (j:ℝ) + (7/16-σ (k+1)/8)
    obtain ⟨hm,hp⟩ := abs_le.mp (hσ (k+1)).le
    have hc : (j:ℝ) ≤ c := by unfold c; linarith
    have hc' : c+1/8 ≤ (j:ℝ)+1 := by unfold c; linarith
    obtain ⟨m,hl,hu,hd⟩ := ih c ((Nat.cast_nonneg j).trans hc)
    have h := fit_unit hb ha (hc.trans hl) (hu.trans hc')
    refine ⟨m,?_,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact h.1
    · rw [pow_succ,← mul_assoc]
      exact h.2
    intro s hs hs'
    rcases hs'.eq_or_lt with rfl|hs'
    · exact digit_defect j (hσ _) hl hu
    exact hd s hs (by omega)

/-- A single nonnegative integer realizes any prescribed signs of the
doubling defects simultaneously on both sides of zero at scales 1 to N-1. -/
theorem prescribe_defects {N : ℕ} {b : ℝ} (hN : 32 ≤ N) (hb : 16 ≤ b)
    (hu : b ≤ 2*(N:ℝ)) (σ : ℕ → ℝ) (hσ : ∀ s, |σ s| = 1) :
    ∃ m : ℕ, (m:ℝ) ≤ (2*(N:ℝ))^N ∧ ∀ s : ℕ, 1 ≤ s → s < N →
      (rnd (2*(m:ℝ)*(b⁻¹)^s):ℝ) - 2*(rnd ((m:ℝ)*(b⁻¹)^s):ℝ) = σ s ∧
      (rnd (-(2*(m:ℝ)*(b⁻¹)^s)):ℝ) - 2*(rnd (-((m:ℝ)*(b⁻¹)^s)):ℝ) = -σ s := by
  obtain ⟨m,_,hm,hd⟩ := fit_digits hb σ hσ (N-1) 0 le_rfl
  refine ⟨m,?_,?_⟩
  · have hb' : 0 < b := by linarith
    rw [show N-1+1=N by omega,inv_pow,← div_eq_mul_inv] at hm
    have h : (m:ℝ) / b^N ≤ 1 := by linarith
    exact ((div_le_one (by positivity : 0 < b^N)).mp h).trans (pow_le_pow_left₀ hb'.le hu N)
  intro s hs hs'
  simpa only [doublingDefect,mul_assoc] using hd s hs (by omega)

end TriangleMoments.LagInterpolation
end
