import TriangleMoments.High.SparseRule
import TriangleMoments.High.FixedGain

/-! A strict separation at identical per-lag budgets. The replacement
orders do not depend on the input signal, the step or the competitor. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Moments FixedGrid CutKernel

variable {N r b : ℕ} {q G D : ℝ} {S : ℕ → Finset ℕ}

theorem replacement.count (h : replacement N r S) :
    (∑ k ∈ range N, (S k).card) = N*(N+1)/2 ∧
    (∑ k ∈ range N, (S k \ range (N-k)).card) ≤ r^2 := by
  constructor
  · have hu := sum_range_reflect (fun i => i) (N+1)
    rw [sum_range_id,Nat.add_sub_cancel,sum_range_succ,Nat.sub_self,add_zero,mul_comm (N+1)] at hu
    exact (sum_congr rfl fun k hk => (h k (mem_range.mp hk)).1).trans hu
  · have hu := sum_le_sum (s:=range N) (fun k hk => (h k (mem_range.mp hk)).2.2.1)
    apply hu.trans
    rw [← sum_filter,sum_const,smul_eq_mul,pow_two]
    have hs : (range N).filter (fun k => k < r) ⊆ range r :=
      fun _ hk => mem_range.mpr (mem_filter.mp hk).2
    exact Nat.mul_le_mul_right r ((card_le_card hs).trans_eq (card_range r))

def sparseRule (N r : ℕ) (q : ℝ) := linearRule N q (thin N (padFilters N r))

theorem sparse_error (hN : 8 ≤ N) (hr : 8*r ≤ N) (hq : 0 < q) (a : Signal) :
    |sparseRule N r q (record N q a) - triangular N a| ≤ 3*N*q*8^N*(4/5:ℝ)^r := by
  have he := thin_error N hq (padFilters N r) a
  have hx : (∑ k ∈ range N, readLag N k (padFilters N r k) (data N a)) = triangular N a :=
    padGrid_exact N r a
  rw [hx] at he
  have hc := sum_le_sum (s:=range N) (fun k hk => padCost hN hr (mem_range.mp hk))
  rw [← mul_sum] at hc
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul_of_nonneg_left (pad_sum_strong hr) (by norm_num))) (by positivity)).trans
  exact le_of_eq (by rw [show (8:ℝ) = 4*2 by norm_num,mul_pow (4:ℝ) 2]; ring)

theorem sparse_error_sharp (hN : 16 ≤ N) (hr : 16*r ≤ N) (hq : 0 < q) (a : Signal) :
    |sparseRule N r q (record N q a) - triangular N a| ≤ 3*(4/5:ℝ)^r*q*8^N := by
  have he := thin_error N hq (padFilters N r) a
  have hx : (∑ k ∈ range N, readLag N k (padFilters N r k) (data N a)) = triangular N a :=
    padGrid_exact N r a
  rw [hx] at he
  have hc := sum_le_sum (s:=range N) (fun k hk => pad_lag_sharp hN hr (mem_range.mp hk))
  rw [← mul_sum] at hc
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  have h := mul_le_mul_of_nonneg_left (pad_middle_sum hN hr) hq.le
  linarith only [h]

/-- The new rule has an observation set of the old size, fixed before
the step is chosen. Common entries do not count as replacements. -/
def gainByReplacement (N r : ℕ) (q G : ℝ) : Prop :=
  ∃ S : ℕ → Finset ℕ, replacement N r S ∧
    (∑ k ∈ range N, (S k).card) = N*(N+1)/2 ∧
    (∑ k ∈ range N, (S k \ range (N-k)).card) ≤ r^2 ∧
    (∀ q' (c d : Codes), (∀ k < N, ∀ s ∈ S k, c s k = d s k) →
      sparseRule N r q' c = sparseRule N r q' d) ∧
    (∀ P, finiteOrders N P → ∀ c : ℝ, ∃ a : Signal, Model.Admissible N a ∧ ∀ z : Signal,
      G*|sparseRule N r q (record N q z) - triangular N z| <
        |linearRule N q P (record N q a) + c - triangular N a|)

theorem replace_of_bound (hN : 32 ≤ N) (hr : 16*r ≤ N) (hq : 0 < q) (hG : 0 < G)
    (hb : ∀ P : Filters, finiteOrders N P → ∀ c R : ℝ,
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) + c - triangular N a| ≤ R) → q*8^N ≤ D*R)
    (hd : D*(G*(3*(4/5:ℝ)^r)) < 1) :
    gainByReplacement N r q G := by
  obtain ⟨S,hS,he⟩ := thin_slots N r
  exact ⟨S,hS,hS.count.1,hS.count.2,he,
    beats_affine hq hG hb hd _ (sparse_error_sharp (by omega) hr hq)⟩

theorem fixed_replacement (G : ℝ) (hG : 0 < G) :
    ∃ r : ℕ, ∀ {N : ℕ} {q : ℝ}, 32 ≤ N → 16*r ≤ N → 0 < q →
      8*N*q*(2*(N:ℝ))^N ≤ 1 → gainByReplacement N r q G := by
  obtain ⟨D,hD,hb⟩ := affine_lower_sharp
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1/(3*D*G) by positivity) (show (4/5:ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hr
  exact ⟨r,fun hn hroom hq hs =>
    replace_of_bound hn hroom hq hG (hb hn hq hs) (by linarith only [hr])⟩

theorem explicit_replacement (hN : 2048 ≤ N) (hbits : (N+1)*(Nat.log 2 N+3) ≤ b) :
    gainByReplacement N (2*Nat.log 2 N+58) ((1/2)^b) 1 := by
  have hs := bits_suffice (by omega : 32 ≤ N) hbits
  exact replace_of_bound (by omega) (logPad_room hN) (by positivity) one_pos
    (fun _ hp c _ h => disk_affine_lower (by omega) (by positivity) hs hp c h) (logPad_gain N)

end TriangleMoments.LagInterpolation
end
