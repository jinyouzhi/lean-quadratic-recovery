import TriangleMoments.Rate.Minimax

/-!
Exact deterministic minimax geometry of the full rounded array.

On each nonempty code fibre, take the midpoint between the infimum
and supremum of the attainable triangular sums. The endpoints need
not be attained. The resulting rule is optimal simultaneously for
all fibres, even when no pair realizes the largest gap.
-/
noncomputable section
namespace TriangleMoments.Risk
open Moments FixedGrid Finset
open scoped ENNReal

variable {N b : ℕ} {a d : Signal} {c : Codes} {r u : ℝ}

/-- All possible target values for the exact integer array c. -/
def fibre (N b : ℕ) (c : Codes) : Set ℝ :=
  {x | ∃ a : Signal, Model.Admissible N a ∧ record N ((1/2)^b) a = c ∧
    triangular N a = x}

/-- A deterministic centre of the feasible target interval.
Only its values on nonempty fibres affect the error. -/
def midrange (N b : ℕ) (c : Codes) : ℝ :=
  (sInf (fibre N b c) + sSup (fibre N b c)) / 2

/-- Absolute separations between admissible signals with identical data. -/
def pairGaps (N b : ℕ) : Set ℝ :=
  {z | ∃ a d : Signal, Model.Admissible N a ∧ Model.Admissible N d ∧
    record N ((1/2)^b) a = record N ((1/2)^b) d ∧
    |triangular N a - triangular N d| = z}

/-- Supremal separation within a code fibre, taken over all codes. -/
def gapSup (N b : ℕ) : ℝ := sSup (pairGaps N b)

theorem triangular_bound (ha : Model.Admissible N a) :
    |triangular N a| ≤ (N:ℝ)^2 := by
  unfold triangular
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Icc 1 N, (N:ℝ) := by
      refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Icc 1 (N-i), (1:ℝ) := by
          refine sum_le_sum fun j hj => ?_
          have hj' := mem_Icc.mp hj
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (ha.1 i hi)).trans
            (ha.1 j (mem_Icc.mpr ⟨hj'.1, hj'.2.trans (Nat.sub_le _ _)⟩))
        _ ≤ (N:ℝ) := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le N i
    _ = _ := by simp [Nat.card_Icc, sq]

private lemma zero_admissible (N : ℕ) : Model.Admissible N (fun _ => 0) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro d r l v _ _ _ _ _ _
    simp only [sum_const_zero, abs_zero]
    positivity
  · intro h _
    simp only [ite_self, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem pairGaps_nonempty (N b : ℕ) : (pairGaps N b).Nonempty :=
  ⟨0, _, _, zero_admissible N, zero_admissible N, rfl, by rw [sub_self, abs_zero]⟩

theorem pairGaps_bounded (N b : ℕ) : BddAbove (pairGaps N b) := by
  refine ⟨2*(N:ℝ)^2, ?_⟩
  rintro _ ⟨a,d,ha,hd,_,rfl⟩
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (triangular_bound ha) (triangular_bound hd))

private lemma fibre_bounded (N b : ℕ) (c : Codes) :
    BddBelow (fibre N b c) ∧ BddAbove (fibre N b c) := by
  refine ⟨⟨-((N:ℝ)^2), ?_⟩, ⟨(N:ℝ)^2, ?_⟩⟩
  · rintro _ ⟨a,ha,_,rfl⟩
    exact (abs_le.mp (triangular_bound ha)).1
  · rintro _ ⟨a,ha,_,rfl⟩
    exact (abs_le.mp (triangular_bound ha)).2

/-- An output covers a nonempty fibre with radius r exactly when it lies
between the two endpoints shifted inwards by the allowed error. -/
theorem covers_fibre_iff (hc : (fibre N b c).Nonempty) :
    (∀ x ∈ fibre N b c, |u-x| ≤ r) ↔
      sSup (fibre N b c) - r ≤ u ∧ u ≤ sInf (fibre N b c) + r := by
  obtain ⟨hl,hu⟩ := fibre_bounded N b c
  constructor
  · intro h
    constructor
    · rw [sub_le_iff_le_add]
      apply csSup_le hc
      intro x hx
      linarith only [(abs_le.mp (h x hx)).1]
    · rw [← sub_le_iff_le_add]
      apply le_csInf hc
      intro x hx
      linarith only [(abs_le.mp (h x hx)).2]
  · rintro ⟨h₁,h₂⟩ x hx
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,csInf_le hl hx,le_csSup hu hx]

theorem fibre_span_le_gapSup (hc : (fibre N b c).Nonempty) :
    sSup (fibre N b c) - sInf (fibre N b c) ≤ gapSup N b := by
  rw [sub_le_iff_le_add]
  apply csSup_le hc
  rintro _ ⟨a,ha,hc₁,rfl⟩
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_csInf hc
  rintro _ ⟨d,hd,hc₂,rfl⟩
  have hgap : |triangular N a - triangular N d| ≤ gapSup N b :=
    le_csSup (pairGaps_bounded N b) ⟨a,d,ha,hd,hc₁.trans hc₂.symm,rfl⟩
  linarith only [le_abs_self (triangular N a - triangular N d),hgap]

/-- The optimal radius of each nonempty fibre is half its span. -/
theorem midrange_error {x : ℝ} (hx : x ∈ fibre N b c) :
    |midrange N b c - x| ≤ (sSup (fibre N b c) - sInf (fibre N b c))/2 := by
  apply (covers_fibre_iff ⟨x,hx⟩).mpr _ x hx
  unfold midrange
  constructor <;> linarith

/-- Even when neither endpoint is feasible, the fibre has a unique
optimal centre at half the span. This does not imply global uniqueness. -/
theorem fibre_centre_unique (hc : (fibre N b c).Nonempty) :
    (∀ x ∈ fibre N b c, |u-x| ≤ (sSup (fibre N b c) - sInf (fibre N b c))/2) ↔
      u = midrange N b c := by
  rw [covers_fibre_iff hc, midrange]
  constructor
  · rintro ⟨h₁,h₂⟩
    linarith
  · intro h
    constructor <;> linarith

theorem fibre_radius_iff (hc : (fibre N b c).Nonempty) :
    (∃ u : ℝ, ∀ x ∈ fibre N b c, |u-x| ≤ r) ↔
      (sSup (fibre N b c) - sInf (fibre N b c))/2 ≤ r := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨h₁,h₂⟩ := (covers_fibre_iff hc).mp hu
    linarith
  · exact fun hr => ⟨midrange N b c, fun _ hx => (midrange_error hx).trans hr⟩

theorem midrange_bound (ha : Model.Admissible N a) :
    |midrange N b (record N ((1/2)^b) a) - triangular N a| ≤ gapSup N b / 2 := by
  have hx : triangular N a ∈ fibre N b (record N ((1/2)^b) a) := ⟨a,ha,rfl,rfl⟩
  exact (midrange_error hx).trans
    (div_le_div_of_nonneg_right (fibre_span_le_gapSup ⟨_,hx⟩) (by norm_num))

theorem gapSup_nonneg (N b : ℕ) : 0 ≤ gapSup N b := by
  obtain ⟨z,hz⟩ := pairGaps_nonempty N b
  apply le_trans _ (le_csSup (pairGaps_bounded N b) hz)
  obtain ⟨a,d,_,_,_,rfl⟩ := hz
  exact abs_nonneg _

/-- The optimum is finite at every signal length, including N below 3. -/
theorem minimax_ne_top (N b : ℕ) : minimax N b ≠ ⊤ :=
  (lt_of_le_of_lt (via_estimator (E:=midrange N b) (fun _ ha => midrange_bound ha))
    ENNReal.ofReal_lt_top).ne

private lemma point_le_worst (E : Codes → ℝ) (ha : Model.Admissible N a) :
    ENNReal.ofReal |E (record N ((1/2)^b) a) - triangular N a| ≤ worst N b E :=
  le_iSup (fun x : {x : Signal // Model.Admissible N x} =>
    ENNReal.ofReal |E (record N ((1/2)^b) x) - triangular N x|) ⟨a,ha⟩

/-- Any indistinguishable pair forces a real lower bound on the minimax error,
even if some candidate estimators have unbounded worst-case error. -/
theorem same_code_gap_le (ha : Model.Admissible N a) (hd : Model.Admissible N d)
    (he : record N ((1/2)^b) a = record N ((1/2)^b) d) :
    |triangular N a - triangular N d| ≤ 2*risk N b := by
  have h : ENNReal.ofReal (|triangular N a - triangular N d| / 2) ≤ minimax N b := by
    apply le_iInf
    intro E
    let v := E (record N ((1/2)^b) d)
    have hx : ENNReal.ofReal |v-triangular N a| ≤ worst N b E := by
      simpa only [he] using point_le_worst (b:=b) E ha
    have hy : ENNReal.ofReal |v-triangular N d| ≤ worst N b E :=
      point_le_worst E hd
    have ht := abs_sub_le (triangular N a) v (triangular N d)
    rw [abs_sub_comm (triangular N a) v] at ht
    rcases le_total |v-triangular N a| |v-triangular N d| with hle|hle
    · exact (ENNReal.ofReal_le_ofReal (by linarith only [ht,hle])).trans hy
    · exact (ENNReal.ofReal_le_ofReal (by linarith only [ht,hle])).trans hx
  have hr := ENNReal.toReal_mono (minimax_ne_top N b) h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  unfold risk
  linarith only [hr]

/-- Exact radius formula for deterministic recovery from the full array.
Neither the supremal pair gap nor the endpoints of a fibre need be attained. -/
theorem risk_eq_half_gap (N b : ℕ) : risk N b = gapSup N b / 2 := by
  have hn := gapSup_nonneg N b
  apply le_antisymm
  · exact (ENNReal.le_ofReal_iff_toReal_le (minimax_ne_top N b) (by positivity)).mp
      (via_estimator (E:=midrange N b) fun _ ha => midrange_bound ha)
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    apply csSup_le (pairGaps_nonempty N b)
    rintro _ ⟨a,d,ha,hd,he,rfl⟩
    exact same_code_gap_le ha hd he

theorem minimax_eq_half_gap (N b : ℕ) :
    minimax N b = ENNReal.ofReal (gapSup N b / 2) := by
  rw [← risk_eq_half_gap, risk, ENNReal.ofReal_toReal (minimax_ne_top N b)]

/-- The midpoint rule attains the infimum in the extended-real definition. -/
theorem midrange_optimal (N b : ℕ) : worst N b (midrange N b) = minimax N b := by
  apply le_antisymm _ (iInf_le (worst N b) _)
  change worst N b (midrange N b) ≤ minimax N b
  rw [minimax_eq_half_gap]
  exact iSup_le fun a => ENNReal.ofReal_le_ofReal (midrange_bound a.property)

theorem optimal_rule_exists (N b : ℕ) :
    ∃ E : Codes → ℝ, worst N b E = minimax N b ∧
      ∀ a : Signal, Model.Admissible N a →
        |E (record N ((1/2)^b) a) - triangular N a| ≤ risk N b := by
  refine ⟨midrange N b, midrange_optimal N b, fun a ha => ?_⟩
  rw [risk_eq_half_gap]
  exact midrange_bound ha

/-- All minimax rules are obtained by choosing a value in this interval
on each nonempty code fibre. Unattainable codes do not restrict the rule. -/
theorem optimal_iff (E : Codes → ℝ) :
    worst N b E = minimax N b ↔
      ∀ c : Codes, (fibre N b c).Nonempty →
        sSup (fibre N b c) - risk N b ≤ E c ∧ E c ≤ sInf (fibre N b c) + risk N b := by
  constructor
  · intro h c hc
    apply (covers_fibre_iff hc).mp
    rintro _ ⟨a,ha,rfl,rfl⟩
    have ht := ENNReal.toReal_mono (minimax_ne_top N b)
      ((point_le_worst (b:=b) E ha).trans_eq h)
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  · intro h
    apply le_antisymm _ (iInf_le (worst N b) E)
    apply iSup_le
    intro a
    have hx : triangular N a ∈ fibre N b (record N ((1/2)^b) a) :=
      ⟨a,a.property,rfl,rfl⟩
    have ht := (covers_fibre_iff ⟨_,hx⟩).mpr (h _ ⟨_,hx⟩) _ hx
    exact (ENNReal.ofReal_le_ofReal ht).trans_eq (ENNReal.ofReal_toReal (minimax_ne_top N b))

/-- The factor two in same_code_gap_le is sharp up to arbitrary slack. -/
theorem near_extremal_pair (N b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a d : Signal, Model.Admissible N a ∧ Model.Admissible N d ∧
      record N ((1/2)^b) a = record N ((1/2)^b) d ∧
      2*risk N b - ε < |triangular N a - triangular N d| := by
  have hs : 2*risk N b - ε < sSup (pairGaps N b) := by
    rw [risk_eq_half_gap, gapSup]
    linarith
  obtain ⟨_,⟨a,d,ha,hd,he,rfl⟩,hgap⟩ := exists_lt_of_lt_csSup (pairGaps_nonempty N b) hs
  exact ⟨a,d,ha,hd,he,hgap⟩

end TriangleMoments.Risk
end
