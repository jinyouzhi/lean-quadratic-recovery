import TriangleMoments.High.Certificate32
import TriangleMoments.High.CoreBound

/-! The integer checks imply exact real interpolation and a coefficient bound.
The verification uses no assumptions about how the table was found. -/
noncomputable section
namespace TriangleMoments.Design32
open Finset Polynomial Moments CutKernel LagInterpolation

def poly : List Entry → ℝ[X]
  | [] => 0
  | v::xs => C (v.2:ℝ)*X^v.1 + poly xs

def filterRow (r : Row) := C (r.den:ℝ)⁻¹ * poly r.coeffs

private lemma support_poly (xs : List Entry) (s : ℕ) (hs : s ∉ xs.map Prod.fst) :
    (poly xs).coeff s = 0 := by
  induction xs with
  | nil => simp [poly]
  | cons v xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hs
    rw [poly,coeff_add,coeff_C_mul_X_pow,ite_eq_right hs.1,zero_add,ih hs.2]

theorem filter_support (r : Row) : (filterRow r).support ⊆ (orders r).toFinset := by
  intro s hs
  by_contra h
  rw [List.mem_toFinset,orders] at h
  apply mem_support_iff.mp hs
  rw [filterRow,coeff_C_mul,support_poly _ _ h,mul_zero]

private lemma cost_poly (xs : List Entry) : mass (poly xs) ≤ (cost xs:ℝ) := by
  induction xs with
  | nil => simp [mass,poly,cost]
  | cons v xs ih =>
    have he : cost (v::xs) = v.2.natAbs + cost xs := by simp [cost]
    rw [poly,he,Nat.cast_add]
    apply (mass_plus _ _).trans
    refine add_le_add ?_ ih
    apply (mass_X_pow _ _).trans
    rw [← Int.cast_natCast (R:=ℝ) v.2.natAbs,Int.natCast_natAbs,Int.cast_abs]
    simpa only [mul_one,mass_one] using mass_C_mul (v.2:ℝ) 1

private lemma poly_scaled (xs : List Entry) (x : ℕ) (hs : ∀ v ∈ xs, v.1 ≤ 63) :
    (poly xs).eval ((x:ℝ)/64) * 64^63 = (integerValue xs x:ℝ) := by
  induction xs with
  | nil => simp [poly,integerValue]
  | cons v xs ih =>
    have he : integerValue (v::xs) x =
        v.2 * (x:ℤ)^v.1 * 64^(63-v.1) + integerValue xs x := by simp [integerValue]
    rw [poly,eval_add,eval_mul,eval_C,eval_pow,eval_X,add_mul,
        ih (fun a h => hs a (List.mem_cons_of_mem _ h)),he]
    push_cast
    apply congrArg (· + (integerValue xs x:ℝ))
    have hp : (64:ℝ)^63 = 64^v.1*64^(63-v.1) := by
      rw [← pow_add,Nat.add_sub_of_le (hs v (List.mem_cons_self ..))]
    rw [div_pow,hp,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- The effect of any accepted table row, including the double weight
for both orientations at positive lags. -/
theorem row_spec {k : ℕ} {r : Row} (hc : checkRow k r = true) :
    (orders r).length = 32-k ∧ (orders r).Nodup ∧ (∀ s ∈ orders r, s < 64) ∧
    mass (filterRow r) ≤ r.cap ∧ ∀ i ∈ Moments.diag 32 k,
      (filterRow r).eval (midpoint 32 k i) = (cutWeight k i:ℝ) := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hd,hlen⟩,hnodup⟩,hs⟩,hm⟩,he⟩ := hc
  have hden : 0 < (r.den:ℝ) := by exact_mod_cast hd
  refine ⟨hlen,hnodup,fun s hv => ?_,?_,fun i hi => ?_⟩
  · obtain ⟨v,hmem,rfl⟩ := List.mem_map.mp hv
    exact Nat.lt_succ_of_le (hs v hmem)
  · apply (mass_C_mul _ _).trans
    rw [abs_of_pos (inv_pos.mpr hden),inv_mul_le_iff₀ hden,mul_comm]
    exact (cost_poly _).trans (by exact_mod_cast hm)
  · obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have h := he (i-1) (by omega)
    rw [Nat.sub_add_cancel hl] at h
    have hx := poly_scaled r.coeffs (2*i+k) hs
    rw [h] at hx
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] at hx
    rw [filterRow,eval_mul,eval_C,Moments.midpoint]
    simp only [Nat.cast_ofNat,show (2:ℝ)*32=64 by norm_num]
    rw [← div_eq_inv_mul,div_eq_iff hden.ne']
    apply mul_right_cancel₀ (show (64:ℝ)^63 ≠ 0 by positivity)
    exact hx

end TriangleMoments.Design32
end
