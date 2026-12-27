import TriangleMoments.Packet.Base

/-! Parseval estimates for the two translated Dirichlet factors of a packet. -/
noncomputable section
namespace TriangleMoments.Packet.Wave
open Finset FourierBand Cancellation
open scoped ComplexConjugate
variable {N H : ℕ}

def χ (H : ℕ) (s : Bool) (l j : ℕ) : ℂ :=
  if s then tone (8*H) l j else conj (tone (8*H) l j)

def F (N H : ℕ) (s : Bool) (x : ℤ) (j l : ℕ) : ℂ :=
  tone N l x * χ H s l j

def D (N H : ℕ) (s : Bool) (x : ℤ) (j : ℕ) : ℂ :=
  ∑ u ∈ range H, F N H s x j u

def energy (H : ℕ) : ℝ := 8*(H:ℝ)^2

def ratio (N H : ℕ) : ℝ := 7*(H:ℝ)/N

theorem χ_norm (H : ℕ) (s : Bool) (l j : ℕ) : ‖χ H s l j‖ = 1 := by
  cases s <;> simp [χ, tone, phase_norm]

theorem F_norm (N H : ℕ) (s : Bool) (x : ℤ) (j l : ℕ) : ‖F N H s x j l‖ = 1 := by
  rw [F,norm_mul,χ_norm,tone,phase_norm,one_mul]

private lemma tone_add (N l k : ℕ) (x : ℤ) :
    tone N (l+k) x = tone N l x * tone N k x := by
  rw [tone,tone,tone,← CancelData.phase_plus]
  push_cast
  congr 1
  ring

private lemma χ_add (H : ℕ) (s : Bool) (l k j : ℕ) :
    χ H s (l+k) j = χ H s l j * χ H s k j := by
  cases s <;> simp [χ,tone_add,map_mul]

theorem F_add (N H : ℕ) (s : Bool) (x : ℤ) (j l k : ℕ) :
    F N H s x j (l+k) = F N H s x j l * F N H s x j k := by
  rw [F,F,F,tone_add,χ_add]
  ring

private lemma ortho (hH : 1 ≤ H) (s : Bool) {u v : ℕ} (hu : u ∈ range H)
    (hv : v ∈ range H) :
    (∑ j ∈ nodes H, χ H s u j * conj (χ H s v j)) =
      if u = v then ((8*H:ℕ):ℂ) else 0 := by
  simp only [mem_range] at hu hv
  have h (i : ℕ) (hi : i < H) : i+1 ∈ Icc 1 (8*H) := mem_Icc.mpr ⟨by omega,by omega⟩
  have aux : (∑ j ∈ nodes H, χ H s u j * conj (χ H s v j)) =
      ∑ j ∈ nodes H, χ H s (u+1) j * conj (χ H s (v+1) j) := by
    apply sum_congr rfl
    intro j _
    rw [χ_add,χ_add,map_mul,mul_mul_mul_comm,Complex.mul_conj' (χ H s 1 j),χ_norm]
    simp
  rw [aux]
  cases s
  · have hw := tone_ortho (by omega : 3 ≤ 8*H) (dvd_refl _) (h v hv) (h u hu)
    simpa [nodes,χ,mul_comm,eq_comm] using hw
  · have hw := tone_ortho (by omega : 3 ≤ 8*H) (dvd_refl _) (h u hu) (h v hv)
    simpa [nodes,χ] using hw

private lemma parseval (hH : 1 ≤ H) (s : Bool) (c : ℕ → ℂ) :
    (∑ j ∈ nodes H, ‖∑ u ∈ range H, c u * χ H s u j‖^2) =
      ((8*H:ℕ):ℝ) * ∑ u ∈ range H, ‖c u‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  calc
    _ = ∑ v ∈ range H, (c u * conj (c v)) *
          (∑ j ∈ nodes H, χ H s u j * conj (χ H s v j)) := by
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_eq_single_of_mem u hu]
      · rw [ortho hH s hu hu, ite_eq_left rfl, mul_comm]
        push_cast
        rfl
      · intro v hv hne
        rw [ortho hH s hu hv, ite_eq_right (Ne.symm hne), mul_zero]

theorem D_energy (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x : ℤ) :
    (∑ j ∈ nodes H, ‖D N H s x j‖^2) = energy H := by
  simp only [D,F,parseval hH s (fun i => tone N i x)]
  simp [tone,phase_norm,energy]
  ring

theorem F_step (N H : ℕ) (s : Bool) (x : ℤ) (j l : ℕ) :
    F N H s (x-1) j l = PV.rot N l 1 * F N H s x j l := by
  rw [F,F,← mul_assoc,← PV.tone_shift, Nat.cast_one]

theorem rot_bound (N : ℕ) {u : ℕ} (hu : u ≤ H) :
    ‖1 - PV.rot N u 1‖ ≤ ratio N H := by
  apply (PV.rot_gap N u 1).trans
  rw [ratio, Nat.cast_one, mul_one, ← mul_div_assoc]
  gcongr
  norm_num

theorem D_diff (hH : 1 ≤ H) (N : ℕ) (s : Bool) (x : ℤ) :
    (∑ j ∈ nodes H, ‖D N H s x j - D N H s (x-1) j‖^2) ≤
      (ratio N H)^2 * energy H := by
  let c (u : ℕ) := (1 - PV.rot N u 1) * tone N u x
  have eq (j : ℕ) : D N H s x j - D N H s (x-1) j =
      ∑ u ∈ range H, c u * χ H s u j := by
    rw [D,D,←sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [F_step, ←one_sub_mul, F]
    simp only [c, mul_assoc]
  simp_rw [eq]
  rw [parseval hH]
  have hp : (∑ u ∈ range H, ‖c u‖^2) ≤ ∑ _u ∈ range H, (ratio N H)^2 := by
    refine sum_le_sum fun u hu => ?_
    rw [show ‖c u‖ = ‖1 - PV.rot N u 1‖ by rw [show c u = _ from rfl, norm_mul, tone, phase_norm,mul_one]]
    exact pow_le_pow_left₀ (norm_nonneg _) (rot_bound N (mem_range.mp hu).le) _
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ((8*H:ℕ):ℝ))).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,energy]
  push_cast
  ring

end TriangleMoments.Packet.Wave
end
