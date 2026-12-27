import TriangleMoments.High.TwoShiftRatio

/-! Two real extrapolation points separate the adjacent Newton components.
The second difference across lags eliminates the unknown translated values. -/
noncomputable section
namespace TriangleMoments.LagInterpolation

variable {N : ℕ} {A : ℝ} (hN : 128 ≤ N) (hA : 0 ≤ A)
    (U V : ℕ → ℕ → ℝ)
    (hx : ∀ k ≤ N/32+1, ∀ s ≤ N/32+1,
      U k (s+1) - U (k+1) (s+1) = shiftRatio N k s * (U k s - U (k+1) s))
    (hy : ∀ k ≤ N/32+1, ∀ s ≤ N/32+1,
      V k (s+2) - V (k+1) (s+1) = shiftRatio N k s * (V k (s+1) - V (k+1) s))
    (hh : ∀ k ≤ N/32+3, ∀ s ≤ 2, |U k s + V k s| ≤ ((k:ℝ)+1)*N*A)
    (hd : ∀ k ≤ N/32+3, ∀ s ≤ 1,
      |U k (s+1) + V k (s+1) - (U k s + V k s)/2| ≤ ((k:ℝ)+1)^2*A)

private def shiftX (k s : ℕ) := U k s - U (k+1) s
private def shiftY (k s : ℕ) := V k (s+1) - V (k+1) s
private def shiftQ (k s : ℕ) := shiftX U k s + shiftY V k s
private def shiftT (N k s : ℕ) :=
  (1 - shiftRatio N k s) * shiftX U k s + shiftQ U V (k+1) s
private def shiftG (k s : ℕ) :=
  (U (k+2) s + V (k+2) s) - (U (k+1) s + V (k+1) s) -
    (U (k+1) (s+1) + V (k+1) (s+1)) + (U k (s+1) + V k (s+1))

include hx in
private lemma shift_decomp (k : ℕ) (hk : k ≤ N/32) (s : ℕ) (hs : s ≤ 1) :
    shiftG U V k s = shiftQ U V k s - shiftT U V N k s := by
  have he : shiftG U V k s = shiftX U k (s+1) + shiftY V k s - shiftQ U V (k+1) s := by
    unfold shiftG shiftQ shiftX shiftY
    ring
  have h : shiftX U k (s+1) = shiftRatio N k s * shiftX U k s :=
    hx k (by omega) s (by omega)
  rw [he, h, shiftT]
  unfold shiftQ
  ring

include hN hx hy in
private lemma shift_eliminate (k : ℕ) (hk : k ≤ N/32) :
    shiftRatio N k 0 * shiftG U V k 0 - shiftG U V k 1 =
      (shiftRatio N (k+1) 0 - shiftRatio N k 0) * shiftT U V N k 0 := by
  have hq (j : ℕ) (hj : j ≤ N/32+1) :
      shiftQ U V j 1 = shiftRatio N j 0 * shiftQ U V j 0 := by
    unfold shiftQ shiftX shiftY
    rw [hx j hj 0 (by omega), hy j hj 0 (by omega), mul_add]
  have ht : shiftT U V N k 1 = shiftRatio N (k+1) 0 * shiftT U V N k 0 := by
    have h : shiftX U k 1 = shiftRatio N k 0 * shiftX U k 0 :=
      hx k (by omega) 0 (by omega)
    rw [shiftT, h, hq (k+1) (by omega), ← mul_assoc, shiftRatio_cross (by omega) hk,
      shiftT, mul_assoc, ← mul_add]
  rw [shift_decomp U V hx k hk 0 (by decide), shift_decomp U V hx k hk 1 le_rfl,
    hq k (by omega), ht]
  ring

private lemma bound_four {a b c d L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hc : |c| ≤ L) (hd : |d| ≤ L) : |a-b-c+d| ≤ 4*L := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha, abs_le.mp hb, abs_le.mp hc, abs_le.mp hd]

include hA hh hd in
private lemma shiftG_control (k : ℕ) (hk : k ≤ N/32) :
    |shiftG U V k 0| ≤ 12*((k:ℝ)+1)*N*A ∧
    |shiftG U V k 1 - shiftG U V k 0/2| ≤ 36*((k:ℝ)+1)^2*A := by
  have hc (j : ℕ) (hj : j ≤ k+2) : (j:ℝ)+1 ≤ 3*((k:ℝ)+1) := by
    exact_mod_cast (show j+1 ≤ 3*(k+1) by omega)
  constructor
  · have hb (j : ℕ) (hj : j ≤ k+2) (s : ℕ) (hs : s ≤ 2) :
        |U j s + V j s| ≤ 3*((k:ℝ)+1)*N*A := by
      apply (hh j (by omega) s hs).trans
      gcongr
      exact hc j hj
    exact (bound_four (hb (k+2) le_rfl 0 (by decide)) (hb (k+1) (by omega) 0 (by decide))
      (hb (k+1) (by omega) 1 (by decide)) (hb k (by omega) 1 (by decide))).trans_eq (by ring)
  · have hb (j : ℕ) (hj : j ≤ k+2) (s : ℕ) (hs : s ≤ 1) :
        |U j (s+1) + V j (s+1) - (U j s + V j s)/2| ≤ (3*((k:ℝ)+1))^2*A := by
      apply (hd j (by omega) s hs).trans
      gcongr
      exact hc j hj
    have h := bound_four (hb (k+2) le_rfl 0 (by decide)) (hb (k+1) (by omega) 0 (by decide))
      (hb (k+1) (by omega) 1 le_rfl) (hb k (by omega) 1 le_rfl)
    unfold shiftG
    convert h using 1
    · congr 1
      ring
    · ring

include hN hA hx hy hh hd

private lemma shiftQT_control (k : ℕ) (hk : k ≤ N/32) :
    |shiftT U V N k 0| ≤ 192*((k:ℝ)+1)^2*N*A ∧
    |shiftQ U V k 0| ≤ 204*((k:ℝ)+1)^2*N*A := by
  obtain ⟨hg, hdg⟩ := shiftG_control hA U V hh hd k hk
  have hr : |shiftRatio N k 0 - 1/2| * N ≤ (k:ℝ)+1 := by
    simpa only [Nat.cast_zero, add_zero] using
      shiftRatio_half (N:=N) (by omega) (k:=k) (by omega) (s:=0) (by omega)
  have hm : |shiftRatio N k 0 - 1/2| * |shiftG U V k 0| ≤ 12*((k:ℝ)+1)^2*A := by
    apply (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 12*((k:ℝ)+1)*A)]
  have he : |(shiftRatio N (k+1) 0 - shiftRatio N k 0) * shiftT U V N k 0| ≤
      48*((k:ℝ)+1)^2*A := by
    rw [← shift_eliminate hN U V hx hy k hk,
      show shiftRatio N k 0 * shiftG U V k 0 - shiftG U V k 1 =
        (shiftRatio N k 0 - 1/2) * shiftG U V k 0 -
          (shiftG U V k 1 - shiftG U V k 0/2) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hm hdg).trans_eq (by ring)
  have ht : |shiftT U V N k 0| ≤ 192*((k:ℝ)+1)^2*N*A := by
    calc
      _ ≤ |4*(N:ℝ)*(shiftRatio N (k+1) 0 - shiftRatio N k 0)| * |shiftT U V N k 0| :=
        le_mul_of_one_le_left (abs_nonneg _)
          ((shiftRatio_gap (by omega) hk).trans (le_abs_self _))
      _ = 4*(N:ℝ)*|(shiftRatio N (k+1) 0 - shiftRatio N k 0)*shiftT U V N k 0| := by
        rw [← abs_mul, mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*(N:ℝ))]
      _ ≤ 4*(N:ℝ)*(48*((k:ℝ)+1)^2*A) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hg' : |shiftG U V k 0| ≤ 12*((k:ℝ)+1)^2*N*A := by
    apply hg.trans
    have h : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    gcongr
  refine ⟨ht, ?_⟩
  rw [show shiftQ U V k 0 = shiftG U V k 0 + shiftT U V N k 0 by
    rw [shift_decomp U V hx k hk 0 (by decide), sub_add_cancel]]
  exact (abs_add_le _ _).trans ((add_le_add hg' ht).trans_eq (by ring))

/-- Two adjacent second differences suffice to isolate a single component. -/
theorem twoShift_X (k : ℕ) (hk : k < N/32) :
    |U k 0 - U (k+1) 0| ≤ (10:ℝ)^6*((k:ℝ)+1)^2*N*A := by
  have ht := (shiftQT_control hN hA U V hx hy hh hd k hk.le).1
  have hq := (shiftQT_control hN hA U V hx hy hh hd (k+1) hk).2
  have hq' : |shiftQ U V (k+1) 0| ≤ 816*((k:ℝ)+1)^2*N*A := by
    apply hq.trans
    rw [show 816*((k:ℝ)+1)^2*N*A = 204*(2*((k:ℝ)+1))^2*N*A by ring]
    have h : ((k+1:ℕ):ℝ)+1 ≤ 2*((k:ℝ)+1) := by
      exact_mod_cast (show k+1+1 ≤ 2*(k+1) by omega)
    gcongr
  have hr : 1 ≤ 4*|1-shiftRatio N k 0| := by
    have hm := (shiftRatio_range (N:=N) (by omega) (k:=k) (by omega) (s:=0) (by omega)).2
    linarith only [hm, le_abs_self (1-shiftRatio N k 0)]
  change |shiftX U k 0| ≤ _
  calc
    _ ≤ 4*|1-shiftRatio N k 0| * |shiftX U k 0| :=
      le_mul_of_one_le_left (abs_nonneg _) hr
    _ = 4 * |shiftT U V N k 0 - shiftQ U V (k+1) 0| := by
      rw [shiftT, add_sub_cancel_right, abs_mul, mul_assoc]
    _ ≤ 4 * (|shiftT U V N k 0| + |shiftQ U V (k+1) 0|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ 4 * (192*((k:ℝ)+1)^2*N*A + 816*((k:ℝ)+1)^2*N*A) :=
      mul_le_mul_of_nonneg_left (add_le_add ht hq') (by norm_num)
    _ = 4032*((k:ℝ)+1)^2*N*A := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma shiftX_control (k : ℕ) (hk : k < N/32) (s : ℕ) (hs : s ≤ N/32) :
    |shiftX U k s| ≤ (10:ℝ)^6*((k:ℝ)+1)^2*N*A := by
  induction s with
  | zero => exact twoShift_X hN hA U V hx hy hh hd k hk
  | succ s ih =>
    obtain ⟨hr, hu⟩ := shiftRatio_range (N:=N) (by omega) (k:=k) (by omega) (s:=s) (by omega)
    have he : shiftX U k (s+1) = shiftRatio N k s * shiftX U k s :=
      hx k (by omega) s (by omega)
    rw [he, abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu.trans (by norm_num))).trans (ih (by omega))

private lemma shiftX_diff (k : ℕ) (hk : k < N/32) (s : ℕ) (hs : s ≤ N/32) :
    |shiftX U k (s+1) - shiftX U k s/2| ≤ (10:ℝ)^6*((k:ℝ)+s+1)^3*A := by
  have hb := shiftX_control hN hA U V hx hy hh hd k hk s hs
  have hr := shiftRatio_half (N:=N) (by omega) (k:=k) (by omega) (s:=s) (by omega)
  have he : shiftX U k (s+1) - shiftX U k s/2 =
      (shiftRatio N k s - 1/2) * shiftX U k s := by
    unfold shiftX
    rw [hx k (by omega) s (by omega)]
    ring
  rw [he, abs_mul]
  calc
    _ ≤ |shiftRatio N k s - 1/2| * ((10:ℝ)^6*((k:ℝ)+1)^2*N*A) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = (|shiftRatio N k s - 1/2| * N) * ((10:ℝ)^6*((k:ℝ)+1)^2*A) := by ring
    _ ≤ ((k:ℝ)+s+1) * ((10:ℝ)^6*((k:ℝ)+s+1)^2*A) := by
      have hs' : (k:ℝ)+1 ≤ (k:ℝ)+s+1 := by linarith [Nat.cast_nonneg (α:=ℝ) s]
      gcongr
    _ = _ := by ring

/-- Control the first component and its one-step defect, uniformly on
the smaller square of lags and extrapolation shifts. -/
theorem twoShift_U (hu : ∀ s ≤ N/32+1, |U 0 s| ≤ A) (k : ℕ) (hk : k ≤ N/32) :
    |U k 0| ≤ (10:ℝ)^8*((k:ℝ)+1)^4*N*A ∧
    ∀ s ≤ N/32, |U k (s+1) - U k s/2| ≤ (10:ℝ)^8*((k:ℝ)+s+1)^4*A := by
  induction k with
  | zero =>
    constructor
    · apply (hu 0 (by omega)).trans
      apply le_mul_of_one_le_left hA
      have hn : 128 ≤ (N:ℝ) := by exact_mod_cast hN
      norm_num
      linarith
    · intro s hs
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply (add_le_add (hu (s+1) (by omega))
        (div_le_div_of_nonneg_right (hu s (by omega)) (by norm_num : (0:ℝ) ≤ 2))).trans
      rw [show A+A/2 = (3/2)*A by ring]
      apply mul_le_mul_of_nonneg_right _ hA
      have h : 1 ≤ ((0:ℕ):ℝ)+s+1 := le_add_of_nonneg_left (by positivity)
      exact (show (3/2:ℝ) ≤ 10^8*1 by norm_num).trans
        (mul_le_mul_of_nonneg_left (one_le_pow₀ h) (by positivity))
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    constructor
    · have ht := twoShift_X hN hA U V hx hy hh hd k hk
      calc
        _ = |U k 0 - (U k 0 - U (k+1) 0)| := by rw [sub_sub_cancel]
        _ ≤ |U k 0| + |U k 0 - U (k+1) 0| := abs_sub _ _
        _ ≤ (10:ℝ)^8*((k:ℝ)+1)^4*N*A + (10:ℝ)^6*((k:ℝ)+1)^2*N*A := add_le_add ha ht
        _ ≤ _ := by
          rw [Nat.cast_succ, ← sub_nonneg]
          ring_nf
          positivity
    · intro s hs
      have ht := shiftX_diff hN hA U V hx hy hh hd k hk s hs
      calc
        _ = |(U k (s+1) - U k s/2) - (shiftX U k (s+1) - shiftX U k s/2)| := by
          unfold shiftX
          congr 1
          ring
        _ ≤ |U k (s+1) - U k s/2| + |shiftX U k (s+1) - shiftX U k s/2| := abs_sub _ _
        _ ≤ (10:ℝ)^8*((k:ℝ)+s+1)^4*A + (10:ℝ)^6*((k:ℝ)+s+1)^3*A :=
          add_le_add (hb s hs) ht
        _ ≤ _ := by
          rw [Nat.cast_succ, ← sub_nonneg]
          ring_nf
          positivity

end TriangleMoments.LagInterpolation
end
