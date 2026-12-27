import TriangleMoments.Packet.Cosine
import TriangleMoments.Tools.Mixing

/-! Assemble mutually disjoint frequency packets with independent sign indices. -/
noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand

def columns (B : Finset ℕ) := B.sigma nodes

def U (l : ℕ) (p : Σ _ : ℕ, ℕ) : ℝ :=
  if l ∈ band p.1 then row p.1 l p.2 else 0

def combine (B : Finset ℕ) := Mixing.apply (columns B) U

structure Family (B : Finset ℕ) (L M : ℕ) : Prop where
  start : 1 ≤ L
  bounds : ∀ H ∈ B, L ≤ H ∧ H ≤ M
  sep : ∀ H ∈ B, ∀ J ∈ B, H < J → 4*H ≤ J

namespace Family
variable {B : Finset ℕ} {L M H J l k : ℕ} (h : Family B L M)
include h

lemma positive (hH : H ∈ B) : 1 ≤ H := h.start.trans (h.bounds H hH).1

lemma unique (hH : H ∈ B) (hJ : J ∈ B) (hl : l ∈ band H) (hl' : l ∈ band J) :
    H = J := by
  have hb := h.positive hH
  have hc := h.positive hJ
  simp only [band, mem_Icc] at hl hl'
  rcases lt_trichotomy H J with ht|ht|ht
  · have := h.sep H hH J hJ ht
    omega
  · exact ht
  · have := h.sep J hJ H hH ht
    omega

theorem disjoint : Set.PairwiseDisjoint (B: Set ℕ) band := by
  intro H hH J hJ hne
  exact disjoint_left.mpr fun _ hl hl' => hne (h.unique hH hJ hl hl')

theorem subset : B.biUnion band ⊆ Icc L (3*M) := by
  intro i hi
  obtain ⟨m, hm, hi⟩ := mem_biUnion.mp hi
  have := h.bounds m hm
  simp only [band,mem_Icc] at hi ⊢
  omega

lemma block (hH : H ∈ B) (hl : l ∈ band H) (f : (Σ _ : ℕ, ℕ) → ℝ) :
    (∑ j ∈ columns B, U l j * f j) = ∑ j ∈ nodes H, row H l j * f ⟨H,j⟩ := by
  rw [columns, sum_sigma, sum_eq_single_of_mem H hH]
  · exact sum_congr rfl fun j _ => by simp [U, hl]
  · intro J hJ hne
    have hn : l ∉ band J := fun hx => hne (h.unique hJ hH hx hl)
    simp [U, hn]

theorem localize (hH : H ∈ B) (hl : l ∈ band H) (ε : (Σ _ : ℕ, ℕ) → ℝ) :
    combine B ε l = coeff H (fun j => ε ⟨H,j⟩) l :=
  h.block hH hl ε

theorem ortho : Mixing.Orthogonal (B.biUnion band) (columns B) U := by
  intro x hx y _ hne
  obtain ⟨m, hm, hx⟩ := mem_biUnion.mp hx
  rw [h.block hm hx (U y)]
  by_cases hy : y ∈ band m
  · simpa only [U, ite_eq_left hy] using row_ortho (h.positive hm) hx hy hne
  · simp [U, hy]

theorem diagonal (hH : H ∈ B) (hl : l ∈ band H) :
    (∑ j ∈ columns B, U l j ^ 2) = variance H l := by
  simp only [sq, variance]
  rw [h.block hH hl (U l)]
  simp [U, hl]

theorem var_bound (hl : l ∈ B.biUnion band) : (∑ j ∈ columns B, U l j ^ 2) ≤ 36 := by
  obtain ⟨m,hm,hl⟩ := mem_biUnion.mp hl
  rw [h.diagonal hm hl]
  exact variance_le (h.positive hm) hl

theorem second (ε : (Σ _ : ℕ, ℕ) → ℝ) (hε : ∀ j, |ε j| = 1)
    (H : ℕ) (hH : H ∈ B) :
    (∑ l ∈ band H, (combine B ε l)^2) ≤ 288*(H:ℝ) := by
  apply le_trans _ (coeff_sq (h.positive hH) (ε:=fun j => ε ⟨H,j⟩) (fun j => hε _))
  exact le_of_eq (sum_congr rfl fun l hl => by rw [h.localize hH hl])

theorem trace_bound {N D r : ℕ} {g : ℤ → ℝ} (hN : 128 ≤ N) (hM : 12*M ≤ N)
    (hg : Cancellation.Profile g N D r) (A : ℝ) :
    (4/5:ℝ)*N*A^2*B.card ≤
      ∑ j ∈ columns B, Mixing.quad (B.biUnion band) U (FourierBand.H N A g) j j := by
  rw [Mixing.trace h.ortho, sum_biUnion h.disjoint]
  apply le_trans (b:=∑ _m ∈ B, (4/5:ℝ)*N*A^2)
  · rw [sum_const,nsmul_eq_mul,mul_comm]
  refine sum_le_sum fun m hm => ?_
  calc
    _ = (4/10:ℝ)*N*A^2 * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_ge (h.positive hm)) (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hu := h.subset (mem_biUnion.mpr ⟨m,hm,hi⟩)
      have hf := mem_Icc.mp hu
      have h1 := h.start
      rw [h.diagonal hm hi, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (trace_single hN (by omega) (by omega) hg A)
        (sum_nonneg fun _ _ => sq_nonneg _)

end Family
end TriangleMoments.Packet
end
