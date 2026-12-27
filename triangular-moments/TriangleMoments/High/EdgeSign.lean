import TriangleMoments.High.EdgeSignOne
import TriangleMoments.High.EdgeSignWeight

/-!
The edge data are negative on a final interval of the left half and
positive on an initial interval of the right half. On each side, the
alternating cardinal weights are dominated by the term next to the split.
-/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Finset Polynomial

private lemma inc_signed (n : ℕ) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hm : ∀ t, t+1 < n → f t ≤ f (t+1)) :
    0 ≤ -((-1:ℝ)^n) * (∑ t ∈ range n, (-1:ℝ)^t * f t) ∧
    -((-1:ℝ)^n) * (∑ t ∈ range n, (-1:ℝ)^t * f t) ≤ f (n-1) := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    have h := ih fun t ht => hm t (by omega)
    have h' : f (n-1) ≤ f n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact hm n (by omega)
    have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; simp
    rw [sum_range_succ, pow_succ, Nat.add_sub_cancel, mul_add, mul_neg_one, neg_neg, ← mul_assoc,
      hs, one_mul]
    constructor <;> linarith only [h.1,h.2,h']

private lemma dec_signed (n : ℕ) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hm : ∀ t, t+1 < n → f (t+1) ≤ f t) :
    0 ≤ (∑ t ∈ range n, (-1:ℝ)^t * f t) ∧
    (∑ t ∈ range n, (-1:ℝ)^t * f t) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hf 0
  | succ n ih =>
    cases n with
    | zero => simpa using hf 0
    | succ n =>
      have h := ih (fun t => f (t+1)) (fun _ => hf _) (fun t ht => hm (t+1) (by omega))
      have he (t : ℕ) : (-1:ℝ)^(t+1) * f (t+1) = -((-1:ℝ)^t * f (t+1)) := by
        rw [pow_succ]; ring
      rw [sum_range_succ']
      simp only [he, sum_neg_distrib, pow_zero, one_mul]
      constructor <;> linarith only [h.1,h.2,hm 0 (by omega)]

open EdgeWeights

private lemma edge_expansion {N k : ℕ} (hk : k < N) :
    edgeValue N k = ∑ t ∈ range (N-k),
      edgeTarget N k (t+1) * ((-1:ℝ)^t * weight (N-k) N t) := by
  rw [edgeValue, edgePoly, mesh, eval_finsetSum]
  refine sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C, signed (by omega)]

private lemma edge_polarity {N j : ℕ} (hj : 2*j+1 < N) :
    (-1:ℝ)^j * edgeSign N = (-1:ℝ)^((N-(2*j+1))/2) := by
  have hs : (-1:ℝ)^(2*j) = 1 := by rw [pow_mul]; simp
  rw [edgeSign, polarity]
  split
  · next h =>
    rw [Nat.even_iff] at h
    rw [one_mul, ← pow_add, show j+(N/2-1) = (N-(2*j+1))/2 + 2*j by omega,
      pow_add, hs, mul_one]
  · next h =>
    rw [Nat.even_iff] at h
    rw [← mul_assoc, ← pow_succ, ← pow_add,
      show j+1+(N/2-1) = (N-(2*j+1))/2 + 2*j by omega, pow_add, hs, mul_one]


/-- The sign is determined by the split point for every lag, with no
restriction on its size or parity. -/
theorem edge_signed {N k : ℕ} (hk : k < N) :
    0 ≤ (-1:ℝ)^((N-k)/2) * edgeValue N k := by
  let n := N-k
  let c := n/2
  let l (t : ℕ) := if 2*(t+1+k) ≤ N then 0 else weight n N t
  let r (u : ℕ) := if 2*(c+u+1) ≤ N then weight n N (c+u) else 0
  have hL : ∀ t, 0 ≤ l t := by
    intro t
    unfold l
    split
    · exact le_rfl
    · exact nonneg _ _ _
  have hR : ∀ u, 0 ≤ r u := by
    intro u
    unfold r
    split
    · exact nonneg _ _ _
    · exact le_rfl
  have hm (t : ℕ) (ht : t+1 < c) : l t ≤ l (t+1) := by
    unfold l
    split_ifs
    · exact le_rfl
    · exact nonneg _ _ _
    · omega
    · exact left_mono N ht
  have hn (u : ℕ) (hu : u+1 < n-c) : r (u+1) ≤ r u := by
    have hw := right_anti (n:=n) (t:=c+u) N (by unfold c; omega) (by omega)
    rw [Nat.add_assoc c u 1] at hw
    unfold r
    split_ifs
    · exact hw
    · omega
    · exact nonneg _ _ _
    · exact le_rfl
  let g (t : ℕ) := edgeTarget N k (t+1) * ((-1:ℝ)^t * weight n N t)
  have hl (t : ℕ) (ht : t ∈ range c) : g t = -((-1:ℝ)^t * l t) := by
    have ht' := mem_range.mp ht
    unfold c n at ht'
    unfold g edgeTarget l
    rw [ite_eq_left (by omega : 2*(t+1) ≤ N),
        ite_eq_left (by omega : t+1+(t+1+k) ≤ N)]
    split <;> ring
  have hr (u : ℕ) : g (c+u) = (-1:ℝ)^c * ((-1:ℝ)^u * r u) := by
    have hc : c = (N-k)/2 := rfl
    unfold g edgeTarget r
    rw [ite_eq_right (by omega : ¬2*(c+u+1+k) ≤ N),
        ite_eq_right (by omega : ¬c+u+1+(c+u+1+k) ≤ N), pow_add]
    split <;> ring
  have he : edgeValue N k = -(∑ t ∈ range c, (-1:ℝ)^t * l t) +
      (-1:ℝ)^c * (∑ u ∈ range (n-c), (-1:ℝ)^u * r u) := by
    rw [edge_expansion hk]
    change (∑ t ∈ range n, g t) = _
    have hc : c ≤ n := by unfold c; omega
    have hs := sum_range_add g c (n-c)
    rw [Nat.add_sub_of_le hc] at hs
    rw [hs, ← sum_neg_distrib, mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl hl) (sum_congr rfl (fun j _ => hr j))
  have hs : (-1:ℝ)^c * (-1:ℝ)^c = 1 := by rw [← mul_pow]; simp
  change 0 ≤ (-1:ℝ)^c * edgeValue N k
  rw [he, mul_add, ← mul_assoc, hs, one_mul, ← neg_mul_eq_mul_neg, ← neg_mul]
  exact add_nonneg (inc_signed c l hL hm).1 (dec_signed (n-c) r hR hn).1

theorem edge_odd_all {N j : ℕ} (hk : 2*j+1 < N) :
    0 ≤ (-1:ℝ)^j * (edgeSign N * edgeValue N (2*j+1)) := by
  rw [← mul_assoc, edge_polarity hk]
  exact edge_signed hk

theorem edge_odd {N j : ℕ} (hN : 128 ≤ N) (hk : 32*(2*j+1) ≤ N) :
    0 ≤ (-1:ℝ)^j * (edgeSign N * edgeValue N (2*j+1)) :=
  edge_odd_all (by linarith only [hN,hk])

end TriangleMoments.LagInterpolation
end
