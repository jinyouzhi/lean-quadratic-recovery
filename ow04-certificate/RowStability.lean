import Magnitude
import Weighted

/-! Uniform bounds after an arbitrary single erasure of a finite labelled
family of squared linear measurements. The two original inputs do not
need to be positive on the same set. -/
namespace OW04Local
open Finset
noncomputable section
variable {ι : Type*}

def reduceTo (D : Row) (δ : ℝ) (w u : Vec) : Prop :=
  ∀ i ∈ D, 0 ≤ u i ∧ u i ≤ w i ∧ w i ≤ u i + δ

lemma reduceTo.mono {D : Row} {a b : ℝ} {w u : Vec} (h : reduceTo D a w u)
    (hab : a ≤ b) : reduceTo D b w u :=
  fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.trans (add_le_add_right hab _)⟩

lemma reduceTo.common {D : Row} {a : ℝ} {w u v t : Vec} (h : reduceTo D a w u)
    (h' : reduceTo D a v t) (he : ∀ i ∈ D, u i = t i) : ∀ i ∈ D, |w i-v i| ≤ a := by
  intro i hi
  obtain ⟨_,h1,h2⟩ := h i hi
  obtain ⟨_,h3,h4⟩ := h' i hi
  exact abs_le.mpr ⟨by linarith [he i hi], by linarith [he i hi]⟩

private def extZero (D : Row) (x : D → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ D then x ⟨i,hi⟩ else 0

private lemma extZero_mem {D : Row} (x : D → ℝ) {i : ℕ} (hi : i ∈ D) :
    extZero D x i = x ⟨i,hi⟩ := dite_eq_left hi

private def rowMap (D : Row) (J : Finset ι) (A : ι → Vec) :
    (D → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x j := weighted D (A j) (extZero D x)
  map_add' x y := by
    ext j
    simp only [weighted, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [extZero_mem _ hi,Pi.add_apply,mul_add]
  map_smul' a x := by
    ext j
    simp only [weighted,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [extZero_mem _ hi,Pi.smul_apply,smul_eq_mul]
    ring

private lemma rowMap_restrict (D : Row) (J : Finset ι) (A : ι → Vec) (w : Vec) (j : J) :
    rowMap D J A (fun i => w i) j = weighted D (A j) w := by
  change weighted _ _ _ = _
  unfold weighted
  exact sum_congr rfl fun i hi => by rw [extZero_mem _ hi]

def nearOn (D : Row) (J : Finset ι) (A : ι → Vec) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ∀ w v : Vec, (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
    (∀ j ∈ J, |weighted D (A j) w ^ 2 - weighted D (A j) v ^ 2| ≤ ε^2) →
    ∃ u t, reduceTo D (K*ε) w u ∧ reduceTo D (K*ε) v t ∧
      ∀ j ∈ J, weighted D (A j) u ^ 2 = weighted D (A j) t ^ 2

lemma rows_near (D : Row) (J : Finset ι) (A : ι → Vec) :
    ∃ K : ℝ, 0 < K ∧ nearOn D J A K := by
  obtain ⟨K,hK,h⟩ := Magnitude.near_fibre_square (rowMap D J A)
  refine ⟨K,hK,?_⟩
  intro ε he w v hw hv hd
  obtain ⟨u,t,hu,ht,hm⟩ := h ε he (fun i => w i) (fun i => v i)
    (fun i => hw i i.property) (fun i => hv i i.property)
    (fun j => by simpa only [rowMap_restrict] using hd j j.property)
  refine ⟨extZero D u,extZero D t,?_,?_,fun j hj => hm ⟨j,hj⟩⟩
  · intro i hi
    rw [extZero_mem _ hi]
    exact hu ⟨i,hi⟩
  · intro i hi
    rw [extZero_mem _ hi]
    exact ht ⟨i,hi⟩

lemma erase_near [DecidableEq ι] (D : Row) (J : Finset ι) (A : ι → Vec) :
    ∃ K : ℝ, 0 < K ∧ ∀ e ∈ J, nearOn D (J.erase e) A K := by
  have ha (e : J) := rows_near D (J.erase e.val) A
  obtain ⟨K,hK,h⟩ := uniformBound _ ha (by
    intro e a b hab h ε he w v hw hv hd
    obtain ⟨u,t,hu,ht,hm⟩ := h ε he w v hw hv hd
    have hh := mul_le_mul_of_nonneg_right hab he
    exact ⟨u,t,hu.mono hh,ht.mono hh,hm⟩)
  exact ⟨K,hK,fun e he => h ⟨e,he⟩⟩

def rowSigns (U : Row) (i : ℕ) : ℝ := if i ∈ U then -1 else 1

lemma signs_weighted (D U : Row) (x : Vec) :
    weighted D (rowSigns U) x = lin D U x := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [rowSigns,hi]

/-- Unless the inputs can be reduced to a swap on two coordinates,
the coordinatewise reconstruction error is at most K times the
square root of the largest error of a surviving squared reading. -/
theorem swap_stability {D : Row} {M : Finset Row}
    (hD : 3 ≤ D.card) (h : recovers D M) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ∈ M, ∀ ε : ℝ, 0 ≤ ε → ∀ w v : Vec,
      (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
      (∀ U ∈ M.erase C, |lin D U w ^ 2 - lin D U v ^ 2| ≤ ε^2) →
      (∀ i ∈ D, |w i-v i| ≤ K*ε) ∨
        ∃ u t, reduceTo D (K*ε) w u ∧ reduceTo D (K*ε) v t ∧ twoSwap D u t := by
  obtain ⟨K,hK,hr⟩ := erase_near D M rowSigns
  refine ⟨K,hK,?_⟩
  intro C hC ε he w v hw hv hd
  obtain ⟨u,t,hu,ht,hm⟩ := hr C hC ε he w v hw hv
    (by simpa only [signs_weighted] using hd)
  have hi := (nonnegative_collision_iff hD h hC
    (fun i hi => (hu i hi).1) (fun i hi => (ht i hi).1)).mp
      (by simpa only [signs_weighted] using hm)
  exact hi.imp (hu.common ht) (fun hs => ⟨u,t,hu,ht,hs⟩)

theorem margin_stability {D : Row} {M : Finset Row}
    (hD : 3 ≤ D.card) (h : recovers D M) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ∈ M, ∀ ε : ℝ, 0 ≤ ε → ∀ w v : Vec,
      (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ v i) →
      (∀ U ∈ M.erase C, |lin D U w ^ 2 - lin D U v ^ 2| ≤ ε^2) →
      3 ≤ (D.filter fun i => 2*(K*ε) < w i+v i).card →
      ∀ i ∈ D, |w i-v i| ≤ K*ε := by
  obtain ⟨K,hK,hr⟩ := swap_stability hD h
  refine ⟨K,hK,?_⟩
  intro C hC ε he w v hw hv hd hh
  rcases hr C hC ε he w v hw hv hd with ans|⟨u,t,hu,ht,i,_,j,_,hne,hz,_⟩
  · exact ans
  have hsub : (D.filter fun k => 2*(K*ε) < w k+v k) ⊆ ({i,j} : Row) := by
    intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    by_contra hno
    simp only [mem_insert,mem_singleton,not_or] at hno
    obtain ⟨h1,h2⟩ := hz k hk hno.1 hno.2
    linarith [(hu k hk).2.2,(ht k hk).2.2]
  have hle := hh.trans (card_le_card hsub)
  rw [card_pair hne] at hle
  omega

end
end OW04Local
