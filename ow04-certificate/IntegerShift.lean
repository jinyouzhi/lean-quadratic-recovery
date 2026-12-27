import Reduction

/-!
An integer-direction rank-one perturbation preserves injectivity of a
full-column-rank sign matrix for all irrational scales and for every scale
whose absolute value exceeds the factorial of the number of columns.
-/
namespace OW04Local
open Finset Matrix
noncomputable section

namespace IntegerShift
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Select a square minor by taking a basis among the rows and indexing it
by the column type. This includes the empty matrix. -/
private theorem square_minor (A : Matrix ι κ ℝ)
    (hf : Function.Injective A.mulVecLin) :
    ∃ pick : κ → ι, (A.submatrix pick id).det ≠ 0 := by
  obtain ⟨α, r, hr, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
  let _ : Fintype α := Fintype.ofInjective r hr
  have hc : Fintype.card κ = Fintype.card α := by
    rw [← finrank_span_eq_card hli, hspan, ← A.rank_eq_finrank_span_row, Matrix.rank,
      LinearMap.finrank_range_of_inj hf, Module.finrank_pi]
  let e := Fintype.equivOfCardEq hc
  refine ⟨r ∘ e, ?_⟩
  have hrow : LinearIndependent ℝ (A.submatrix (r ∘ e) id).row :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

/-- Every term of the permutation expansion of a sign determinant has
absolute value one. -/
private theorem sign_bound (A : Matrix κ κ ℝ) (ha : ∀ i j, |A i j| = 1) :
    |A.det| ≤ ((Fintype.card κ).factorial : ℝ) := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm κ, (1:ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_prod]
      simp only [ha, prod_const_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> norm_num
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]

/-- The adjugate leaves only one possible resonant scalar. Its denominator
is a nonzero integer, so its absolute value cannot exceed |det A|. -/
private theorem square_shift (A : Matrix κ κ ℤ) (u v : κ → ℤ)
    {t : ℝ} (x : κ → ℝ)
    (hdet : (A.map (Int.castRingHom ℝ)).det ≠ 0)
    (ht : |(A.map (Int.castRingHom ℝ)).det| < |t| ∨ Irrational t)
    (hz : ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x) i +
      (u i:ℝ)*(t*(∑ j, (v j:ℝ)*x j)) = 0) : x = 0 := by
  let R := A.map (Int.castRingHom ℝ)
  let p := ∑ j, (v j:ℝ)*x j
  let z : κ → ℤ := A.adjugate *ᵥ u
  let k : ℤ := ∑ j, v j*z j
  change R.det ≠ 0 at hdet
  change |R.det| < |t| ∨ Irrational t at ht
  have he : R *ᵥ x = (-(t*p)) • (fun i => (u i:ℝ)) := by
    funext i
    have hi : (R *ᵥ x) i + (u i:ℝ)*(t*p) = 0 := hz i
    change (R *ᵥ x) i = -(t*p)*(u i:ℝ)
    linarith only [hi]
  have hc : R.adjugate *ᵥ (fun i => (u i:ℝ)) = fun i => (z i:ℝ) := by
    have hm : R.adjugate = A.adjugate.map (Int.castRingHom ℝ) :=
      ((Int.castRingHom ℝ).map_adjugate A).symm
    rw [hm]
    funext i
    exact ((Int.castRingHom ℝ).map_mulVec A.adjugate u i).symm
  have hh : R.adjugate *ᵥ R *ᵥ x = R.adjugate *ᵥ ((-(t*p)) • (fun i => (u i:ℝ))) :=
    congrArg (fun y => R.adjugate *ᵥ y) he
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, hc] at hh
  have hv (i : κ) : R.det*x i = -(t*p)*(z i:ℝ) := congrFun hh i
  have heq : R.det*p = (-(t*(k:ℝ)))*p := by
    calc
      _ = ∑ i, (v i:ℝ)*(R.det*x i) := by
        rw [show p = ∑ j, (v j:ℝ)*x j from rfl, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i, (-(t*((v i*z i:ℤ):ℝ)))*p := by
        refine sum_congr rfl fun i _ => ?_
        rw [hv, Int.cast_mul]
        ring
      _ = _ := by rw [← sum_mul, sum_neg_distrib, ← mul_sum, ← Int.cast_sum]
  have hp : p = 0 := by
    by_contra hp
    have hval := mul_right_cancel₀ hp heq
    have hk : k ≠ 0 := by
      intro hk
      exact hdet (by simpa [hk] using hval)
    rcases ht with hb|hi
    · have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
      rw [hval, abs_neg, abs_mul] at hb
      exact hb.not_ge (le_mul_of_one_le_right (abs_nonneg _) hk')
    · have hc' : (A.det:ℝ) = R.det := (Int.castRingHom ℝ).map_det A
      exact (hi.mul_intCast hk).neg.ne_int A.det (hc'.trans hval).symm
  funext i
  exact (mul_eq_zero.mp (by simpa [hp] using hv i : R.det*x i = 0)).resolve_left hdet

/-- A rectangular sign matrix remains injective under any integer-direction
rank-one shift of irrational size or absolute size above the column factorial. -/
theorem shift_injective (A : Matrix ι κ ℤ) (u : ι → ℤ) (v : κ → ℤ)
    (ha : ∀ i j, |(A i j:ℝ)| = 1)
    (hf : Function.Injective (A.map (Int.castRingHom ℝ)).mulVecLin)
    {t : ℝ} (ht : ((Fintype.card κ).factorial:ℝ) < |t| ∨ Irrational t)
    (x : κ → ℝ)
    (hz : ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x) i +
      (u i:ℝ)*(t*(∑ j, (v j:ℝ)*x j)) = 0) : x = 0 := by
  obtain ⟨pick,hdet⟩ := square_minor _ hf
  let M := A.submatrix pick id
  have hs (i j : κ) : |M.map (Int.castRingHom ℝ) i j| = 1 := ha (pick i) j
  exact square_shift M (u ∘ pick) v x hdet (ht.imp_left ((sign_bound _ hs).trans_lt ·))
    (fun i => hz (pick i))

private def signMatrix (T : Row) (S : Finset Row) : Matrix S T ℤ :=
  Matrix.of fun U i => if i.val ∈ U.val then -1 else 1

private lemma restricted_sum {D T : Row} (hT : T ⊆ D) {d : Vec}
    (hd : ∀ i ∈ D, i ∉ T → d i = 0) (w : Vec) :
    (∑ i ∈ D, w i*d i) = ∑ i : T, w i*d i := by
  calc
    _ = ∑ i ∈ T, w i*d i := (sum_subset hT (fun i hi hn => by rw [hd i hi hn, mul_zero])).symm
    _ = _ := (sum_attach T (fun i => w i*d i)).symm

private lemma restricted_lin {D T : Row} {S : Finset Row} (hT : T ⊆ D) {d : Vec}
    (hd : ∀ i ∈ D, i ∉ T → d i = 0) (U : S) :
    lin D U d = ((signMatrix T S).map (Int.castRingHom ℝ) *ᵥ (fun i : T => d i)) U := by
  let w : Vec := fun i => if i ∈ U.val then -1 else 1
  calc
    _ = ∑ i ∈ D, w i*d i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ U.val <;> simp [w,hi]
    _ = ∑ i : T, w i*d i := restricted_sum hT hd w
    _ = _ := by
      rw [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ U.val <;> simp [signMatrix,w,hi]

private lemma injective_of_fullOn {D T : Row} {S : Finset Row}
    (hT : T ⊆ D) (hf : fullOn D T S) :
    Function.Injective ((signMatrix T S).map (Int.castRingHom ℝ)).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let w : Vec := fun i => if hi : i ∈ T then x ⟨i,hi⟩ else 0
  have hw : ∀ i ∈ D, i ∉ T → w i = 0 := by
    intro i _ hi
    exact dite_eq_right hi
  have hres : (fun i : T => w i) = x := by
    funext i
    simp [w,i.property]
  have hz (U : Row) (hU : U ∈ S) : lin D U w = 0 := by
    rw [restricted_lin hT hw (⟨U,hU⟩ : S), hres]
    exact congrFun hx ⟨U,hU⟩
  funext i
  exact (congrFun hres i).symm.trans (hf w hw hz i (hT i.property))

end IntegerShift

open IntegerShift

private theorem shift_on_support {D T : Row} {S J : Finset Row} {t : ℝ}
    (hT : T ⊆ D) (hf : fullOn D T S) (ht : (Nat.factorial T.card : ℝ) < |t| ∨ Irrational t)
    (d : Vec) (hd : ∀ i ∈ D, i ∉ T → d i = 0)
    (hz : ∀ U ∈ S, lin D U d +
      (if U ∈ J then t * ∑ i ∈ D, ((i:ℝ)+1)*d i else 0) = 0) :
    ∀ i ∈ D, d i = 0 := by
  let u : S → ℤ := fun U => if U.val ∈ J then 1 else 0
  let v : T → ℤ := fun i => (i.val:ℤ) + 1
  let x : T → ℝ := fun i => d i
  have hs (U : S) (i : T) : |(signMatrix T S U i : ℝ)| = 1 := by
    by_cases hi : i.val ∈ U.val <;> simp [signMatrix,hi]
  have hsize : ((Fintype.card T).factorial:ℝ) < |t| ∨ Irrational t := by
    rwa [Fintype.card_coe]
  have hw : (∑ i ∈ D, ((i:ℝ)+1)*d i) = ∑ i : T, (v i:ℝ)*x i := by
    rw [restricted_sum hT hd (fun i => (i:ℝ)+1)]
    simp [v,x]
  have hx : x = 0 := by
    apply shift_injective (signMatrix T S) u v hs (injective_of_fullOn hT hf) hsize
    intro U
    have h := hz U U.property
    rw [restricted_lin hT hd U, hw] at h
    by_cases hu : U.val ∈ J <;> simpa [u,hu,x] using h
  intro i hi
  by_cases hi' : i ∈ T
  · exact congrFun hx ⟨i,hi'⟩
  · exact hd i hi hi'

/-- Adding a common large multiple of the weighted coordinate sum to
any subset of rows preserves full rank on the chosen support T. -/
theorem fullOn_shift {D T : Row} {S J : Finset Row} {t : ℝ}
    (hT : T ⊆ D) (hf : fullOn D T S) (ht : (Nat.factorial D.card : ℝ) < t)
    (d : Vec) (hd : ∀ i ∈ D, i ∉ T → d i = 0)
    (hz : ∀ U ∈ S, lin D U d +
      (if U ∈ J then t * ∑ i ∈ D, ((i:ℝ)+1)*d i else 0) = 0) :
    ∀ i ∈ D, d i = 0 := by
  apply shift_on_support hT hf (t:=t) _ d hd hz
  left
  apply lt_of_le_of_lt _ (ht.trans_le (le_abs_self _))
  exact_mod_cast Nat.factorial_le (card_le_card hT)

/-- An irrational shift works without any size constraint. -/
theorem fullOn_shift_irrational {D T : Row} {S J : Finset Row} {t : ℝ}
    (hT : T ⊆ D) (hf : fullOn D T S) (ht : Irrational t)
    (d : Vec) (hd : ∀ i ∈ D, i ∉ T → d i = 0)
    (hz : ∀ U ∈ S, lin D U d +
      (if U ∈ J then t * ∑ i ∈ D, ((i:ℝ)+1)*d i else 0) = 0) :
    ∀ i ∈ D, d i = 0 :=
  shift_on_support hT hf (Or.inr ht) d hd hz

end
end OW04Local
