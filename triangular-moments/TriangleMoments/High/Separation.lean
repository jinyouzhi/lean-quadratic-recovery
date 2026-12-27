import TriangleMoments.High.PadBound

/-! The additional coordinates used by the padded filters. -/
noncomputable section
namespace TriangleMoments
namespace LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N r : ℕ} {q : ℝ}

/-- At the first r lags use the next r orders beyond the triangular grid. -/
def extras (N r : ℕ) : Finset (ℕ × ℕ) :=
  ((range r) ×ˢ (range r)).image (fun z => (N-z.1+z.2,z.1))

theorem extras_card (N r : ℕ) : (extras N r).card = r^2 := by
  have hinj : Function.Injective (fun z : ℕ × ℕ => (N-z.1+z.2,z.1)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [extras,card_image_of_injective _ hinj,card_product,card_range,pow_two]

theorem extras_outside {s k : ℕ} (h : (s,k) ∈ extras N r) : N ≤ s+k := by
  obtain ⟨⟨i,j⟩,_,hh⟩ := mem_image.mp h
  simp only [Prod.mk.injEq] at hh
  omega

theorem pad_support {c d : Codes}
    (he : ∀ s k, s+k < N ∨ (s,k) ∈ extras N r → c s k = d s k) :
    linearRule N q (padFilters N r) c = linearRule N q (padFilters N r) d := by
  rw [linearRule,linearRule]
  congr 1
  refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
  have ht := mem_range.mp hk
  have hd := le_natDegree_of_ne_zero (mem_support_iff.mp hs)
  unfold padFilters at hd
  have hl := hd.trans (padGrid_order _ _ _ _)
  unfold order at hl
  dsimp only
  rw [he]
  by_cases hh : s+k < N
  · exact Or.inl hh
  right
  have hr : k < r := by split at hl <;> omega
  rw [ite_eq_left hr] at hl
  exact mem_image.mpr ⟨(k,s-(N-k)),
    mem_product.mpr ⟨mem_range.mpr hr,mem_range.mpr (by omega)⟩,
    Prod.ext (by dsimp; omega) rfl⟩

end LagInterpolation
end TriangleMoments
end
