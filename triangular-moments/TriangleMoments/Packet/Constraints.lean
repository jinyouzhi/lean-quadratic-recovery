import TriangleMoments.Packet.Stack
import TriangleMoments.Signal.SignsApplyEnergy
import TriangleMoments.Signal.ParsevalAtom
import TriangleMoments.Signal.EnergyProfile
import TriangleMoments.Signal.MaxGainBound

/-! Only arithmetic progressions require a tail estimate. The singleton
constraint will hold deterministically for all packet signs. -/
noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand FourierBand.Probe Cancellation

def progressions (N : ℕ) := (both N).filter fun q => q.2.isRight

def functional (N : ℕ) (A : ℝ) (g : ℤ → ℝ) (B : Finset ℕ) (p : Bool × Row) :=
  Mixing.pull (B.biUnion band) U (entry N A tilt g p)

variable {B : Finset ℕ} {N L M : ℕ} {A : ℝ} {g : ℤ → ℝ}
  {ε : (Σ _ : ℕ, ℕ) → ℝ}

private theorem prog_aux {d r l v : ℕ} (hd : 1 ≤ d)
    (hl : 20 ≤ Real.log N) (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096) :
    2*(20*Real.log N)*(36*(128*A^2*(marks (.inr (d,r,l,v))).card)) ≤
    (bound N (.inr (d,r,l,v)))^2 := by
  have hp : 0 ≤ 1+((Icc l v).card:ℝ)/d := by positivity
  have h0 : 0 ≤ Real.log N := by linarith
  calc
    _ ≤ 2*(20*Real.log N)*(36*(128*(Real.log N/4096)^2*
        (2*(1+((Icc l v).card:ℝ)/d)))) := by
      gcongr
      exact size_progression hd _ _ _
    _ ≤ _ := by
      change _ ≤ (256 * Real.sqrt (1 + ((Icc l v).card:ℝ)/d) * (Real.log N)^2)^2
      rw [mul_pow, mul_pow, Real.sq_sqrt hp]
      have hh := mul_nonneg hp (show 0 ≤ (Real.log N)^3 by positivity)
      linarith only [hh, mul_le_mul_of_nonneg_right hl hh]

theorem Family.progression_energy (h : Family B L M)
    (hN : 128 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N) (hM : 12*M ≤ N)
    (hl : 20 ≤ Real.log N) (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096)
    (hg : Profile g N (radius N L) (L/18)) (p : Bool × Row)
    (hp : p ∈ progressions N) :
    2*(20*Real.log N)*(∑ j ∈ columns B, functional N A g B p j ^ 2) ≤
      (bound N p.2)^2 := by
  rcases p with ⟨b,i|⟨d,r,l,v⟩⟩
  · simp [progressions] at hp
  have hq := (mem_filter.mp hp).1
  simp only [both,rows,mem_product,inr_mem_disjSum,mem_Icc,mem_range] at hq
  have hd : 1 ≤ d := by tauto
  have hi : marks (.inr (d,r,l,v)) ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h0 : 0 ≤ Real.log N := by linarith
  refine le_trans ?_ (prog_aux (r:=r) (l:=l) (v:=v) hd hl hA hA')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold functional
  rw [Mixing.energy h.ortho]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((entry_sq b _).trans (atom_parseval (by omega : 3 ≤ N) (by omega) (by omega)
      h.subset hA tilt_unit (profile_abs hg) (profile_lip hL hLN hg) hi))
    (by norm_num : (0:ℝ) ≤ 36))
  rw [mul_sum]
  exact sum_le_sum fun i hi' => (mul_le_mul_of_nonneg_left
    (h.var_bound hi') (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem from_progressions
    (hunit : ∀ x : ℤ, ‖signal N A tilt g (B.biUnion band) (combine B ε) x‖ ≤ 1)
    (ht : ∀ p ∈ progressions N,
      |∑ j ∈ columns B, functional N A g B p j * ε j| ≤ bound N p.2) :
    GoodAP N (aRe N A tilt g (B.biUnion band) (combine B ε)) ∧
    GoodAP N (aIm N A tilt g (B.biUnion band) (combine B ε)) := by
  have comp (b : Bool) : GoodAP N
      (fun i => component b (signal N A tilt g (B.biUnion band) (combine B ε) i)) := by
    apply good_of_bounds
    intro p hp
    cases p with
    | inl i =>
      rw [marks,sum_singleton,bound]
      cases b
      · exact (Complex.abs_im_le_norm _).trans (hunit _)
      · exact (Complex.abs_re_le_norm _).trans (hunit _)
    | inr r =>
      have hw := ht (b,.inr r) (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩)
      unfold functional at hw
      rw [Mixing.linear, readout] at hw
      exact hw
  exact ⟨comp true, comp false⟩

theorem max_unit (hN : 128 ≤ N)
    (hunit : ∀ x : ℤ, ‖signal N A tilt g (B.biUnion band) (combine B ε) x‖ ≤ 1) :
    G N A g (B.biUnion band) (combine B ε) ≤ (N:ℝ)^8 := by
  have hu : 1 ≤ (N:ℝ)^3/8 := by
    have he : (128:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [pow_le_pow_left₀ (by norm_num) he 3]
  have hr : ∀ i, |aRe N A tilt g (B.biUnion band) (combine B ε) i| ≤ (N:ℝ)^3/8 :=
    fun i => (Complex.abs_re_le_norm _).trans ((hunit i).trans hu)
  have hi : ∀ i, |aIm N A tilt g (B.biUnion band) (combine B ε) i| ≤ (N:ℝ)^3/8 :=
    fun i => (Complex.abs_im_le_norm _).trans ((hunit i).trans hu)
  unfold G
  linarith only [(le_abs_self _).trans (tri_bound hr),
    (neg_le_abs _).trans (tri_bound hi), show 0 ≤ (N:ℝ)^8 by positivity]

end TriangleMoments.Packet
end
