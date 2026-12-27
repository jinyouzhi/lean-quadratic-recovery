import TriangleMoments.High.MixSeries

/-! Replace finite differences of an approximately geometric row by
powers of −1/2, then apply the exponential generating function test.
Only the rows up to ⌊N/32⌋ need to satisfy a comparison estimate. -/

noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset

/-- Iterated forward difference on the integer mesh. -/
def meshDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, s => f s
  | r+1, f, s => meshDiff r f (s+1) - meshDiff r f s

private lemma mesh_error {R : ℕ} {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ≤ R, |f (s+1) - f s/2| ≤ M) (r s : ℕ) (hrs : s+r ≤ R) :
    |meshDiff r f s - (-1/2:ℝ)^r * f s| ≤ 3^r*M := by
  induction r generalizing s with
  | zero => simpa [meshDiff] using hM
  | succ r ih =>
    let e := fun t => meshDiff r f t - (-1/2:ℝ)^r * f t
    have he : meshDiff (r+1) f s - (-1/2:ℝ)^(r+1) * f s =
        e (s+1) - e s + (-1/2:ℝ)^r * (f (s+1) - f s/2) := by
      rw [meshDiff,pow_succ]
      unfold e
      ring
    have hp : |(-1/2:ℝ)^r * (f (s+1) - f s/2)| ≤ 3^r*M := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by norm_num) r)
        (h s (by omega)) (abs_nonneg _) (by positivity)
    rw [he]
    apply (abs_add_le _ _).trans
    have hh : |e (s+1)-e s| ≤ 3^r*M + 3^r*M :=
      (abs_sub _ _).trans (add_le_add (ih (s+1) (by omega)) (ih s (by omega)))
    exact (add_le_add hh hp).trans_eq (by ring)

/-- A common error bound for the known coefficients and for the tail
where N < 32k. -/
private def mixBudget (k : ℕ) (A : ℝ) : ℝ :=
  10^8*((k:ℝ)+1)^4*(32*((k:ℝ)+1))*A

private lemma mixBudget_le {k : ℕ} {A x y : ℝ} (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hx' : x ≤ (k:ℝ)+1) (hy : 0 ≤ y) (hy' : y ≤ 32*((k:ℝ)+1)) :
    10^8*x^4*y*A ≤ mixBudget k A := by
  unfold mixBudget
  gcongr

private lemma budget_geometric {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    4^k * mixBudget k A + A ≤ (10000000000:ℝ)^(k+1)*A := by
  have hk : (k:ℝ)+1 ≤ 2^k := by
    exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  have he : (4:ℝ)^k * ((2:ℝ)^k)^5 = 128^k := by
    rw [← pow_mul,Nat.mul_comm k 5,pow_mul,← mul_pow]
    norm_num
  calc
    _ = (32*10^8*(4^k*((k:ℝ)+1)^5)+1)*A := by unfold mixBudget; ring
    _ ≤ (32*10^8*(4^k*((2:ℝ)^k)^5)+1)*A := by gcongr
    _ ≤ _ := by
      rw [he,pow_succ (10000000000:ℝ)]
      apply mul_le_mul_of_nonneg_right _ hA
      have hp : (128:ℝ)^k ≤ 10000000000^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      linarith only [hp,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10000000000) (n:=k)]

private lemma mix_row_error {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (u w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ r ≤ k, |(-1/2:ℝ)^r*u (k-r) - w r| ≤ 3^r*mixBudget k A)
    (hy : |u k + (∑ r ∈ range (k+1), (k.choose r:ℝ)*w r) - y| ≤ A) :
    |binMix u k - y| ≤ (10000000000:ℝ)^(k+1)*A := by
  apply le_trans _ (budget_geometric hA k)
  apply (abs_sub_le _ (u k + ∑ r ∈ range (k+1), (k.choose r:ℝ)*w r) _).trans
  apply add_le_add _ hy
  rw [binMix,add_sub_add_left_eq_sub,← sum_sub_distrib,show (4:ℝ) = 3+1 by norm_num,
    add_pow,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k.choose r)),
    one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_left (hw r (Nat.lt_succ_iff.mp (mem_range.mp hr)))
    (Nat.cast_nonneg (α:=ℝ) (k.choose r))).trans_eq
  ring

/-- Local geometric control and the finite-difference relation force the
first odd coefficient to have size O(A) with an absolute constant. -/
theorem mix_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (A : ℝ) (U V : ℕ → ℕ → ℝ) (β : ℕ → ℝ),
      128 ≤ N → 0 ≤ A →
      (∀ k ≤ N/32, |U k 0| ≤ (10:ℝ)^8*((k:ℝ)+1)^4*N*A ∧
        ∀ s ≤ N/32, |U k (s+1) - U k s/2| ≤ (10:ℝ)^8*((k:ℝ)+s+1)^4*A) →
      (∀ k ≤ N/32, V k 0 = ∑ r ∈ range (k+1), (k.choose r:ℝ) * meshDiff r (U (k-r)) 0) →
      (∀ k ≤ N/32, |U k 0 + V k 0 - β k| ≤ A) →
      (∀ j : ℕ, 2*j+1 ≤ N/32 → 0 ≤ (-1:ℝ)^j * β (2*j+1)) → β 1 ≤ C * A := by
  obtain ⟨C,hC,h⟩ := mix_lower 10000000000 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N A U V β hN hA hU hV hclose hβ
  let u := fun k => if k ≤ N/32 then U k 0 else 0
  let b := fun k => if k ≤ N/32 then β k else 0
  have hu : ∃ K : ℕ, ∀ k, K < k → u k = 0 :=
    ⟨N/32, fun _ hk => ite_eq_right (not_le.mpr hk)⟩
  have hb (j : ℕ) : 0 ≤ (-1:ℝ)^j*b (2*j+1) := by
    unfold b
    split
    · exact hβ j (by assumption)
    simp
  rw [show β 1 = b 1 by unfold b; rw [ite_eq_left (by omega : 1 ≤ N/32)]]
  apply h u b A hA hu hb
  intro k
  have hM : 0 ≤ mixBudget k A := by unfold mixBudget; positivity
  by_cases hk : k ≤ N/32
  · apply mix_row_error hA k u (fun r => meshDiff r (U (k-r)) 0)
    · intro r hr
      have hi : k-r ≤ N/32 := by omega
      rw [show u (k-r) = U (k-r) 0 from ite_eq_left hi,abs_sub_comm]
      apply mesh_error (R:=r) hM _ r 0 (by omega)
      intro s hs
      apply ((hU (k-r) hi).2 s (by omega)).trans
      have hx : ((k-r:ℕ):ℝ)+s+1 ≤ (k:ℝ)+1 := by
        exact_mod_cast (show k-r+s+1 ≤ k+1 by omega)
      simpa only [mul_one] using mixBudget_le hA (by positivity) hx zero_le_one
        (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    · rw [← hV k hk]
      simpa only [u,b,ite_eq_left hk] using hclose k hk
  · apply mix_row_error hA k u (fun _ => 0)
    · intro r _
      have hl : |u (k-r)| ≤ mixBudget k A := by
        unfold u
        split
        · apply (hU (k-r) (by assumption)).1.trans
          exact mixBudget_le hA (by positivity)
            (by exact_mod_cast (show k-r+1 ≤ k+1 by omega)) (by positivity)
            (by exact_mod_cast (show N ≤ 32*(k+1) by omega))
        rwa [abs_zero]
      rw [sub_zero,abs_mul,abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by norm_num) r)
        hl (abs_nonneg _) (by positivity)
    · simpa [u,b,hk] using hA

end TriangleMoments.LagInterpolation
end
