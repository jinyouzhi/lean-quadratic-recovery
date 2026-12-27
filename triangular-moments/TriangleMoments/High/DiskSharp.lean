import TriangleMoments.High.DiskNeedle

/-! Explicit square-root loss on the balanced model. The constants are
uniform for every length starting at 32. -/
noncomputable section
namespace TriangleMoments.LagInterpolation
open Polynomial Finset Moments FixedGrid

variable {N : ℕ} {P : Filters} {ρ q R : ℝ}

theorem disk_units (hN : 32 ≤ N) (hp : finiteOrders N P) (hr : 0 ≤ ρ)
    (hb : probeBounds N P ρ) :
    (8:ℝ)^N ≤ 32768 * N * Real.sqrt N * ρ := by
  have hx := approximate_disk (by omega : 4 ≤ N) hr (adjacentPoly N P)
    (adjacent_degree (by omega) hp) (adjacent_near (by omega) hp hb)
  obtain ⟨hz,hz'⟩ := disk_room (by omega : 2 ≤ N)
  have ha := adjacent_disk hN hp hr hb hz hz'
  apply (central_product_lower (by omega : 3 ≤ N)).trans
  rw [mul_assoc (128*(N:ℝ))]
  apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
  calc
    _ ≤ 128*(N:ℝ)*(8*Real.sqrt N*(31*ρ+ρ)) := by gcongr
    _ = _ := by ring

theorem disk_linear_lower (hN : 32 ≤ N) (hq : 0 < q)
    (hscale : 8*N*q*(2*(N:ℝ))^N ≤ 1) (hp : finiteOrders N P) (hR : 0 ≤ R)
    (h : ∀ a : Signal, Model.Admissible N a →
      |linearRule N q P (record N q a) - triangular N a| ≤ R) :
    q*8^N ≤ 32768*Real.sqrt N*R := by
  have hn : (0:ℝ) < N := by positivity
  have hb : probeBounds N P (R/((N:ℝ)*q)) := by
    apply bounds_from_model (by omega) hq hscale
    rw [mul_div_cancel₀ _ (by positivity : (N:ℝ)*q ≠ 0)]
    exact h
  have ht := disk_units hN hp (by positivity) hb
  field_simp at ht
  linarith only [ht]

end TriangleMoments.LagInterpolation
end
