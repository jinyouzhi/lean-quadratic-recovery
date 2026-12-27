import TriangleMoments.Packet.Envelope
import TriangleMoments.Packet.Window
import TriangleMoments.Packet.Constraints
import TriangleMoments.Rate.MovingBand

/-! One sign vector gives an admissible pair with large gap and small
total discrepancy, uniformly over all orders and all lags. -/
noncomputable section
namespace TriangleMoments.Packet
open Finset FourierBand Cancellation Risk Moments FixedGrid

variable {B : Finset ℕ} {N L M b : ℕ} {A : ℝ} {g : ℤ → ℝ}

private theorem loss (hN : 128 ≤ N) :
    ((progressions N).card:ℝ)*2*Real.exp (-(20*Real.log N))*(N:ℝ)^8 < 1 := by
  have hh : ((progressions N).card:ℝ) ≤ 16*(N:ℝ)^4 :=
    le_trans (by exact_mod_cast (show (progressions N).card ≤ (Probe.both N).card from
      card_le_card (filter_subset _ _))) (Probe.card_both (by omega))
  apply lt_of_le_of_lt _ (loss_one (x:=(N:ℝ)) (by exact_mod_cast (show 2 ≤ N by omega)))
  gcongr

/-- The deterministic pointwise estimate holds even for signs excluded
by the progression tests. This gives a uniform bound on the exceptional gain. -/
theorem Family.select (h : Family B L M)
    (hN : 128 ≤ N) (hL : 512 ≤ L) (hLN : L ≤ N) (hM : 12*M ≤ N)
    (hl : 20 ≤ Real.log N) (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096)
    (ha : A*Real.sqrt M ≤ Real.sqrt N/4096)
    (hg : Profile g N (radius N L) (L/18))
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hb : 4 ≤ (N:ℝ)*A^2*B.card) :
    ∃ ε : (Σ _ : ℕ, ℕ) → ℝ, (∀ j, |ε j| = 1) ∧
      Model.Admissible N (aRe N A tilt g (B.biUnion band) (combine B ε)) ∧
      Model.Admissible N (aIm N A tilt g (B.biUnion band) (combine B ε)) ∧
      (N:ℝ)*A^2*B.card/4 ≤ G N A g (B.biUnion band) (combine B ε) := by
  let S := B.biUnion band
  let T := (N:ℝ)*A^2*B.card/4
  have ht : 1 ≤ T := by unfold T; linarith
  have ht' : 2*T ≤ ∑ j ∈ columns B, Mixing.quad S U (FourierBand.H N A g) j j := by
    apply le_trans _ (h.trace_bound hN hM hg A)
    unfold T
    linarith only [hb]
  have hr : 0 < 20*Real.log N := by linarith
  obtain ⟨ε,hε,hp,hd⟩ := Signs.choose (columns B) (progressions N)
    (functional N A g B) (fun p => Probe.bound N p.2)
    (fun e => G N A g S (combine B e))
    (Mixing.quad S U (FourierBand.H N A g)) hr (zero_lt_one.trans_le ht)
    (fun p _ => Probe.bound_pos (by omega) p)
    (h.progression_energy hN hL hLN hM hl hA hA' hg)
    (fun e _ => (trace_form hg A S (combine B e)).trans
      (Mixing.quadratic S (columns B) U (FourierBand.H N A g) e)) ht'
    (fun _ he => max_unit hN (h.unit_bound hN hL hLN hA ha hg he))
    ((loss hN).trans_le ht)
  obtain ⟨hr',hi'⟩ := from_progressions (h.unit_bound hN hL hLN hA ha hg hε) hp
  obtain ⟨h1,h2⟩ := packet_admissible hN hL hLN (by omega : 4*(3*M) ≤ N)
    h.subset (fun _ hH => (h.bounds _ hH).1) h.sep hA hA' hg
    (h.second ε hε) hroot hlog hr' hi'
  exact ⟨ε,hε,h1,h2,hd⟩

theorem Family.collision (h : Family B L M)
    (hN : 128 ≤ N) (hL : 1048576 ≤ L) (hLN : L ≤ N) (hM : 12*M ≤ N)
    (hl : 20 ≤ Real.log N) (hA : 0 ≤ A) (hA' : A ≤ Real.log N/4096)
    (ha : A*Real.sqrt M ≤ Real.sqrt N/4096)
    (hroot : (N:ℝ) ≤ (L:ℝ)^2) (hlog : (Real.log N)^4 ≤ (L:ℝ))
    (hroom : Real.log N ≤ (L:ℝ)/65536)
    (hb : 4 ≤ (N:ℝ)*A^2*B.card) (hbit : 10*b < L) :
    ∃ a c : Signal, Model.Admissible N a ∧ Model.Admissible N c ∧
      record N ((1/2)^b) a = record N ((1/2)^b) c ∧
      (N:ℝ)*A^2*B.card/8 ≤ |triangular N a - triangular N c| := by
  have hscale : 8*L ≤ N := by
    have hne : B.Nonempty := by
      by_contra! he
      norm_num [he] at hb
    obtain ⟨H,hH⟩ := hne
    have hbounds := h.bounds H hH
    omega
  have hg := paper_profile (by omega : 4 ≤ N) (by omega : 0 < L) hscale
  obtain ⟨ε,hε,hre,him,hd⟩ := h.select hN (by omega) hLN hM hl hA hA' ha hg hroot hlog hb
  have hx := data_close_weighted (by omega : 64 ≤ N) (by omega) hLN
    (by omega : 4*(3*M) ≤ N) h.subset hA tilt_unit hg hre him
  have hm := h.mass_bound hN (by omega) hM hA hA' hε
  have h0 : 0 ≤ ∑ j ∈ B.biUnion band, |combine B ε j| * amp N A j :=
    sum_nonneg fun j _ => by unfold amp; positivity
  have hq : (2:ℝ)^(-((L:ℝ)/10)) < (1/2:ℝ)^b := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
    have hbr : 10*(b:ℝ) < L := by exact_mod_cast hbit
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hδ := (raw_total (by omega) hLN h0 hm).trans_lt
    ((packet_rate (by omega) hL hroom).trans_lt hq)
  rw [show (N:ℝ)*A^2*B.card/8 = (N:ℝ)*A^2*B.card/4/2 by ring]
  unfold G at hd
  exact same_codes hre him hx (by positivity) hδ (by positivity) hd

end TriangleMoments.Packet
end
