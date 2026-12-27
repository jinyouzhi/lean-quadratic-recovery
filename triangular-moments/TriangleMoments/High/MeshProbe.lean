import TriangleMoments.High.Mesh

/-!
For each small positive lag, a balanced probe with its first entry at
site 1 controls the corresponding row's nonconstant coefficients. At the
exact integer scale, every pair in that lag recovers the edge data.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N k : ℕ} {P : Filters} {ρ : ℝ}

private theorem select_lag (hN : 32 ≤ N) (hp : finiteOrders N P)
    (hk : 8*(k+2) ≤ N) :
    ∃ m : ℕ, (m:ℝ) ≤ (2*(N:ℝ))^N ∧
      -applyRow (P k) (defect m (group1 N 1 (1+k))) = osc (P k) := by
  have hlo : 16 ≤ 2*(N:ℝ)/(k+2) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show 16*(k+2) ≤ 2*N by omega)
  have hhi : 2*(N:ℝ)/(k+2) ≤ 2*N :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  obtain ⟨m,hm,hs⟩ := prescribe_defects hN hlo hhi (direction (P k)) (abs_direction _)
  have ha : -applyRow (P k) (defect m (group1 N 1 (1+k))) =
      applyRow (P k) (fun s => -defect m (group1 N 1 (1+k)) s) := by
    simp [applyRow]
  refine ⟨m,hm,ha.trans (applyRow_sign _ _ (by simp [defect1]) ?_)⟩
  intro s hs' h1
  have hl := hp.low (by omega : k < N) hs'
  have h₀ := (hs s h1 (by omega)).2
  have hh (a : ℕ) : digits a (group1 N 1 (1+k)) s =
      (rnd (-((a:ℝ)*((2*(N:ℝ)/(k+2))⁻¹)^s)):ℝ) := by
    rw [digits, group1, mul_neg, inv_div, Nat.cast_add, Nat.cast_one,
        show 1+(1+(k:ℝ)) = k+2 by ring]
  rw [defect, hh, hh]
  push_cast
  linarith only [h₀]

theorem mesh_osc_wide (hN : 32 ≤ N) (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    (hk : 8*(k+2) ≤ N) : osc (P k) ≤ 9*ρ := by
  have h := controlled_of_bounds hb
  have hu := first_osc hN hp h
  by_cases hk0 : k = 0
  · subst k
    linarith only [hu,osc_nonneg (P 0)]
  obtain ⟨m,hm,he⟩ := select_lag hN hp hk
  have hh := (abs_le.mp (h 1 (1+k) le_rfl (by omega) (by omega) m hm)).1
  rw [show 1+k-1 = k by omega] at hh
  have h0 := (abs_le.mp (applyRow_osc (P 0) (defect m (group0 N 1 (1+k)))
    (defect0 _ _ _ _) (fun s _ => defect_bound _ _ s))).2
  linarith only [hh,h0,hu,he]

theorem mesh_osc (hN : 128 ≤ N) (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    (hk : k ≤ N/32+3) : osc (P k) ≤ 9*ρ :=
  mesh_osc_wide (by omega) hp hb (by omega)

/-- The exact readings have the edge response on every positive lag
in the triangular array. -/
theorem mesh_probe_all (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    (hk : k < N) (hk0 : 0 < k) (i : ℕ) (hi : i ∈ Finset.Icc 1 (N-k)) :
    |(P 0).eval ((i:ℝ)/N) + (P 0).eval (↑(i+k:ℕ)/(N:ℝ)) -
      (P k).eval ((N:ℝ)⁻¹*((i:ℝ)+k/2)) - edgeTarget N k i| ≤ ρ/(2*(N:ℝ))^N := by
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hn : 0 < N := by omega
  have hij : i < i+k := by omega
  have hji : i+k ≤ N := by omega
  have hl := hb i (i+k) hi hij hji (largeScale N)
    (by rw [large_cast]; linarith [show 0 ≤ (2*(N:ℝ))^N by positivity])
  have hmid : ((i:ℝ)+↑(i+k:ℕ))/(2*N) = (N:ℝ)⁻¹*((i:ℝ)+k/2) := by
    push_cast
    field_simp
    ring
  rw [exact_response hn hp hi hij hji, targetPair, pair_tri hi hij hji, one_pow, one_mul,
      ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), large_cast, hmid,
      show i+k-i = k by omega] at hl
  rw [le_div_iff₀' (by positivity)]
  exact hl

theorem mesh_probe (hN : 128 ≤ N) (hp : finiteOrders N P) (hb : probeBounds N P ρ)
    (hk : k ≤ N/32+3) (hk0 : 0 < k) (i : ℕ) (hi : i ∈ Finset.Icc 1 (N-k)) :
    |(P 0).eval ((i:ℝ)/N) + (P 0).eval (↑(i+k:ℕ)/(N:ℝ)) -
      (P k).eval ((N:ℝ)⁻¹*((i:ℝ)+k/2)) - edgeTarget N k i| ≤ ρ/(2*(N:ℝ))^N :=
  mesh_probe_all hp hb (by omega) hk0 i hi

end TriangleMoments.LagInterpolation
end
