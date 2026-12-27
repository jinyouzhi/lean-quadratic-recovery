import TriangleMoments.High.PadWidth
import TriangleMoments.High.AffineLaw
import TriangleMoments.High.CoreBound
import TriangleMoments.High.Separation

/-! Improving upon every affine estimator on the observation triangle.
There is an explicit logarithmic width at finite length. For each
prescribed factor of improvement a fixed width suffices eventually. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N b r : ℕ} {q G D : ℝ}

/-- A common statement of the comparison, including the set of extra
measurements and its cardinality. -/
def gainOn (N r : ℕ) (q G : ℝ) : Prop :=
  let H := extras N r
  let E := linearRule N q (padFilters N r)
  H.card = r^2 ∧ (∀ s k, (s,k) ∈ H → N ≤ s+k) ∧
  (∀ c d : Codes, (∀ s k, s+k < N ∨ (s,k) ∈ H → c s k = d s k) → E c = E d) ∧
  (∀ P, finiteOrders N P → ∀ c : ℝ, ∃ a : Signal, Model.Admissible N a ∧ ∀ z : Signal,
    G*|E (record N q z) - triangular N z| <
      |linearRule N q P (record N q a) + c - triangular N a|)

theorem beats_affine (hq : 0 < q) (hG : 0 < G)
    (hb : ∀ P : Filters, finiteOrders N P → ∀ c R : ℝ,
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) + c - triangular N a| ≤ R) → q*8^N ≤ D*R)
    (hd : D*(G*(3*(4/5:ℝ)^r)) < 1)
    (E : Codes → ℝ) (hE : ∀ z, |E (record N q z) - triangular N z| ≤ 3*(4/5:ℝ)^r*q*8^N) :
    ∀ P, finiteOrders N P → ∀ c : ℝ, ∃ a : Signal, Model.Admissible N a ∧ ∀ z : Signal,
    G*|E (record N q z) - triangular N z| <
      |linearRule N q P (record N q a) + c - triangular N a| := by
  intro P hp c
  have ht : ∃ a : Signal, Model.Admissible N a ∧ G*(3*(4/5:ℝ)^r*q*8^N) <
      |linearRule N q P (record N q a) + c - triangular N a| := by
    by_contra! h
    have hw := hb P hp c _ h
    have hz := mul_lt_mul_of_pos_right hd (show 0 < q*8^N by positivity)
    linarith only [hw,hz]
  obtain ⟨a,ha,he⟩ := ht
  exact ⟨a,ha,fun z => (mul_le_mul_of_nonneg_left
    (hE z) hG.le).trans_lt he⟩

theorem gain_of_bound (hN : 32 ≤ N) (hr : 16*r ≤ N) (hq : 0 < q) (hG : 0 < G)
    (hb : ∀ P : Filters, finiteOrders N P → ∀ c R : ℝ,
      (∀ a : Signal, Model.Admissible N a →
        |linearRule N q P (record N q a) + c - triangular N a| ≤ R) → q*8^N ≤ D*R)
    (hd : D*(G*(3*(4/5:ℝ)^r)) < 1) :
    gainOn N r q G := by
  refine ⟨extras_card _ _,fun _ _ h => extras_outside h,fun _ _ h => pad_support h,?_⟩
  exact beats_affine hq hG hb hd _ (pad_rule_sharp (by omega) hr hq)

/-- For each gain, the number r² of extra moments can be fixed before N
or the grid spacing is chosen. This compares worst cases, allowing bias. -/
theorem fixed_enlargement (G : ℝ) (hG : 0 < G) :
    ∃ r : ℕ, ∀ {N : ℕ} {q : ℝ}, 32 ≤ N → 16*r ≤ N → 0 < q →
      8*N*q*(2*(N:ℝ))^N ≤ 1 → gainOn N r q G := by
  obtain ⟨D,hD,hb⟩ := affine_lower_sharp
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1/(3*D*G) by positivity) (show (4/5:ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hr
  exact ⟨r,fun hn hroom hq hs =>
    gain_of_bound hn hroom hq hG (hb hn hq hs) (by linarith only [hr])⟩

/-- A computable width of 2 floor(log₂ N) + 58. For instance N=2048
uses 6400 extra entries. -/
theorem explicit_enlargement (hN : 2048 ≤ N) (hbits : (N+1)*(Nat.log 2 N+3) ≤ b) :
    gainOn N (2*Nat.log 2 N+58) ((1/2)^b) 1 := by
  have hs := bits_suffice (by omega : 32 ≤ N) hbits
  exact gain_of_bound (by omega) (logPad_room hN) (by positivity) one_pos
    (fun _ hp c _ h => disk_affine_lower (by omega) (by positivity) hs hp c h) (logPad_gain N)

end TriangleMoments.LagInterpolation
end
