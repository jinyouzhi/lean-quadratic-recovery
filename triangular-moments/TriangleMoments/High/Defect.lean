import TriangleMoments.High.LinearGrid
import TriangleMoments.High.Digits

/-! A doubling identity for the prescribed rounding grid. The two
nonzero lags of a balanced probe give control of the nonconstant
coefficients of the first two lag polynomials. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N i j k m : ℕ} {P : Filters} {ρ : ℝ}

def group0 (N i j : ℕ) (s : ℕ) : ℝ :=
  ((i:ℝ)/N)^s + ((j:ℝ)/N)^s

def group1 (N i j : ℕ) (s : ℕ) : ℝ :=
  -(((i:ℝ)+j)/(2*N))^s

def digits (m : ℕ) (g : ℕ → ℝ) (s : ℕ) : ℝ :=
  rnd ((m:ℝ)*g s)

def defect (m : ℕ) (g : ℕ → ℝ) (s : ℕ) : ℝ :=
  digits (2*m) g s - 2*digits m g s

theorem rnd_unit_error (x : ℝ) : |(rnd x:ℝ)-x| ≤ 1/2 := by
  rw [rnd,abs_le]
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem rnd_integer (n : ℤ) : (rnd (n:ℝ):ℝ) = n := by
  unfold rnd
  rw [Int.floor_intCast_add]
  norm_num

theorem rnd_translate (x : ℝ) (n : ℕ) : (rnd (x+n):ℝ) = (rnd x:ℝ)+n := by
  unfold rnd
  rw [add_right_comm,Int.floor_add_natCast]
  push_cast
  rfl

theorem defect_zero (m : ℕ) {g : ℕ → ℝ} (h : ∃ z : ℤ, g 0 = z) :
    defect m g 0 = 0 := by
  obtain ⟨z,hz⟩ := h
  have eq (n : ℕ) : digits n g 0 = (n:ℝ)*z := by
    unfold digits
    rw [hz,show (n:ℝ)*z = ((n*z:ℤ):ℝ) by push_cast; rfl, rnd_integer]
  rw [defect,eq,eq]
  push_cast
  ring

theorem defect_bound (m : ℕ) (g : ℕ → ℝ) (s : ℕ) : |defect m g s| ≤ 2 := by
  unfold defect digits
  push_cast
  have ha := abs_le.mp (rnd_unit_error ((m:ℝ)*g s))
  have hb := abs_le.mp (rnd_unit_error (2*(m:ℝ)*g s))
  rw [abs_le]
  constructor <;> linarith

theorem defect0 (m N i j : ℕ) : defect m (group0 N i j) 0 = 0 :=
  defect_zero m ⟨2,by norm_num [group0]⟩

theorem defect1 (m N i j : ℕ) : defect m (group1 N i j) 0 = 0 :=
  defect_zero m ⟨-1,by norm_num [group1]⟩

def controlled (N : ℕ) (P : Filters) (ρ : ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ N → ∀ m : ℕ, (m:ℝ) ≤ (2*(N:ℝ))^N →
    |applyRow (P 0) (defect m (group0 N i j)) +
      applyRow (P (j-i)) (defect m (group1 N i j))| ≤ 3*ρ

private theorem select_first (hN : 32 ≤ N) (hp : finiteOrders N P) :
    ∃ m : ℕ, (m:ℝ) ≤ (2*(N:ℝ))^N ∧
      applyRow (P 0) (defect m (group0 N 1 N)) = osc (P 0) := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m,hm,hs⟩ := prescribe_defects hN (by linarith : 16 ≤ (N:ℝ)) (by linarith)
    (direction (P 0)) (abs_direction _)
  refine ⟨m,hm,applyRow_sign _ _ (defect0 _ _ _ _) ?_⟩
  intro s hs' h1
  have h₀ := (hs s h1 (by simpa using hp.low (k:=0) (by omega) hs')).1
  have hh (a : ℕ) : digits a (group0 N 1 N) s =
      (rnd ((a:ℝ)*((N:ℝ)⁻¹)^s):ℝ) + a := by
    rw [digits,group0,Nat.cast_one,one_div,div_self (by linarith : (N:ℝ) ≠ 0),
      one_pow,mul_add,mul_one,rnd_translate]
  rw [defect,hh,hh]
  push_cast
  linarith

theorem first_osc (hN : 32 ≤ N) (hp : finiteOrders N P) (h : controlled N P ρ) :
    osc (P 0) ≤ 3*ρ := by
  obtain ⟨m,hm,he⟩ := select_first hN hp
  have hh := h 1 N le_rfl (by omega) le_rfl m hm
  have hz : applyRow (P (N-1)) (defect m (group1 N 1 N)) = 0 := by
    apply sum_eq_zero
    intro s hs
    have hl := hp.low (by omega : N-1 < N) hs
    rw [show s=0 by omega,defect1,mul_zero]
  rw [he,hz,add_zero,abs_of_nonneg (osc_nonneg _)] at hh
  exact hh

private theorem select_second (hN : 32 ≤ N) (hp : finiteOrders N P) :
    ∃ m : ℕ, (m:ℝ) ≤ (2*(N:ℝ))^N ∧
      -applyRow (P 1) (defect m (group1 N 1 2)) = osc (P 1) := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m,hm,hs⟩ := prescribe_defects hN (by linarith : 16 ≤ 2*(N:ℝ)/3) (by linarith)
    (direction (P 1)) (abs_direction _)
  have ha : -applyRow (P 1) (defect m (group1 N 1 2)) =
      applyRow (P 1) (fun s => -defect m (group1 N 1 2) s) := by
    simp [applyRow]
  refine ⟨m,hm,ha.trans (applyRow_sign _ _ (by simp [defect1]) ?_)⟩
  intro s hs' h1
  have hl := hp.low (by omega : 1 < N) hs'
  have h₀ := (hs s h1 (by omega)).2
  have hh (a : ℕ) : digits a (group1 N 1 2) s =
      (rnd (-((a:ℝ)*((2*(N:ℝ)/3)⁻¹)^s)):ℝ) := by
    rw [digits,group1,mul_neg,inv_div]
    norm_num
  rw [defect,hh,hh]
  push_cast
  linarith

theorem second_osc (hN : 32 ≤ N) (hp : finiteOrders N P) (h : controlled N P ρ) :
    osc (P 1) ≤ 9*ρ := by
  obtain ⟨m,hm,he⟩ := select_second hN hp
  have hh := h 1 2 le_rfl (by decide) (by omega) m hm
  have hh' := (abs_le.mp hh).1
  rw [show 2-1= (1:ℕ) by decide] at hh'
  have hb := (abs_le.mp (applyRow_osc (P 0) (defect m (group0 N 1 2))
    (defect0 _ _ _ _) (fun s _ => defect_bound _ _ s))).2
  linarith only [hh',hb,first_osc hN hp h,he]

end TriangleMoments.LagInterpolation
end
