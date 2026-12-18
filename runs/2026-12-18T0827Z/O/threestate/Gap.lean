import OAI.Probability.ThreeState.Main
/-!
# O152 `threestate`: exactly what OpenAI's library leaves unproved of Theorem thm:threshold (run 2026-12-18T0827Z)

The manuscript ("The exact reconstruction threshold for the three-state symmetric channel", Theorem
thm:threshold) claims, for every integer `b ≥ 2` (regular tree) and every real `d > 1` (Poisson tree) and every
admissible `-1/2 ≤ λ ≤ 1`: reconstruction iff `dλ² > 1`, non-reconstruction at equality, and on the negative side
reconstruction exactly when `d > 4` and `λ < -d^{-1/2}`; "in particular, the three-coloring channel `λ = -1/2` is
non-reconstructible at branching parameter four in both models".

OpenAI's scope document 229 puts non-reconstruction outside the comparator challenge. OpenAI's library (the import
closure of `OAI.Probability.ThreeState.Main`, read from our CI build artifact of line O-threestate-sup) proves the
threshold only `*_in_proved_region`: `dλ² > 1`, or `λ ≥ 0`, or `d|λ| ≤ 1`, or `4dλ² ≤ 1`, plus `b = 2` and
`d ≤ 2` outright (`binary_exact_threshold`, `poisson_le_two_exact_threshold`).

This file proves, from the library:

* `subcritReg_iff_gap`, `subcritPoi_iff_gap`: non-reconstruction at or below the threshold for every admissible
  `λ` (`SubcritReg`, `SubcritPoi`, word for word the named hypotheses of run 2026-12-03T2228Z's
  `ClosureSup.lean`, on which all 16 open O152 readings rest) is EQUIVALENT to non-reconstruction on the gap
  region alone: `b ≥ 3` (resp. `d > 2`), `λ < 0`, `d|λ| > 1`, `4dλ² > 1`, `dλ² ≤ 1` (`GapReg`, `GapPoi`).
  So the single unchecked mathematical link behind the 16 readings is `GapReg ∧ GapPoi`.
* `gapReg_nonempty`, `gapPoi_nonempty`: the gap region is nonempty for every `b ≥ 3` and every `d > 2`;
  `gapReg_empty_two`, `gapPoi_empty_le_two`: it is empty for `b = 2` and `d ≤ 2`.
* `three_coloring_in_gapReg`, `three_coloring_in_gapPoi`: the manuscript's "in particular" case
  (`b = 4` resp. `d = 4`, `λ = -1/2`) lies in the gap: no theorem of the library's import closure proves it.

Within the solution's import closure only (the build artifact holds nothing else): a module of the release outside
that closure could prove more.
-/

open Filter Topology

namespace ThreeStateGap

/-- Word for word `ThreeStateClosure.SubcritReg` (run 2026-12-03T2228Z, `ClosureSup.lean`). -/
def SubcritReg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam), (b : ℝ) * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.regularAdvantage b lam h) atTop (𝓝 0)

/-- Word for word `ThreeStateClosure.SubcritPoi`. -/
def SubcritPoi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam), d * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.poissonAdvantage d hd lam h) atTop (𝓝 0)

/-- The region of the regular model where the library proves no non-reconstruction. -/
def InGapReg (b : ℕ) (lam : ℝ) : Prop :=
  3 ≤ b ∧ lam < 0 ∧ 1 < (b : ℝ) * |lam| ∧ 1 < 4 * (b : ℝ) * lam ^ 2 ∧ (b : ℝ) * lam ^ 2 ≤ 1

/-- The region of the Poisson model where the library proves no non-reconstruction. -/
def InGapPoi (d lam : ℝ) : Prop :=
  2 < d ∧ lam < 0 ∧ 1 < d * |lam| ∧ 1 < 4 * d * lam ^ 2 ∧ d * lam ^ 2 ≤ 1

/-- Non-reconstruction on the regular gap region only. -/
def GapReg : Prop :=
  ∀ b : ℕ, ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam), InGapReg b lam →
    Tendsto (OAI.ThreeState.regularAdvantage b lam h) atTop (𝓝 0)

/-- Non-reconstruction on the Poisson gap region only. -/
def GapPoi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam), InGapPoi d lam →
    Tendsto (OAI.ThreeState.poissonAdvantage d hd lam h) atTop (𝓝 0)

theorem subcritReg_iff_gap : SubcritReg ↔ GapReg := by
  constructor
  · intro hS b lam h hg
    exact hS b (by have := hg.1; omega) lam h hg.2.2.2.2
  · intro hG b hb lam h hc
    by_cases hreg : 0 ≤ lam ∨ (b : ℝ) * |lam| ≤ 1 ∨ 4 * (b : ℝ) * lam ^ 2 ≤ 1
    · exact OAI.ThreeState.regular_nonreconstruction_in_proved_region b hb lam h hc hreg
    · push_neg at hreg
      obtain ⟨hneg, hdob, hsmall⟩ := hreg
      rcases Nat.lt_or_ge b 3 with hb3 | hb3
      · have hb2 : b = 2 := by omega
        subst hb2
        exact (OAI.ThreeState.binary_exact_threshold lam h).2 hc
      · exact hG b lam h ⟨hb3, hneg, hdob, hsmall, hc⟩

theorem subcritPoi_iff_gap : SubcritPoi ↔ GapPoi := by
  constructor
  · intro hS d hd lam h hg
    exact hS d hd lam h hg.2.2.2.2
  · intro hG d hd lam h hc
    by_cases hreg : 0 ≤ lam ∨ d * |lam| ≤ 1 ∨ 4 * d * lam ^ 2 ≤ 1
    · exact OAI.ThreeState.poisson_nonreconstruction_in_proved_region d hd lam h hc hreg
    · push_neg at hreg
      obtain ⟨hneg, hdob, hsmall⟩ := hreg
      rcases le_or_gt d 2 with hd2 | hd2
      · exact (OAI.ThreeState.poisson_le_two_exact_threshold d hd hd2 lam h).2 hc
      · exact hG d hd lam h ⟨hd2, hneg, hdob, hsmall, hc⟩

/-- The manuscript's three-coloring case, regular model, is in the gap. -/
theorem three_coloring_in_gapReg : InGapReg 4 (-1 / 2) := by
  refine ⟨le_refl _ |>.trans' (by norm_num), by norm_num, ?_, ?_, ?_⟩ <;>
    norm_num [abs_of_neg]

/-- The manuscript's three-coloring case, Poisson model, is in the gap. -/
theorem three_coloring_in_gapPoi : InGapPoi 4 (-1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num [abs_of_neg]

/-- The gap is empty in the binary regular model (the library proves `b = 2` outright). -/
theorem gapReg_empty_two (lam : ℝ) (h : OAI.ThreeState.Admissible lam) : ¬ InGapReg 2 lam := by
  rintro ⟨hb, -, -, -, -⟩
  omega

/-- The gap is empty for `d ≤ 2` in the Poisson model. -/
theorem gapPoi_empty_le_two (d lam : ℝ) (hd : d ≤ 2) : ¬ InGapPoi d lam := by
  rintro ⟨h2, -, -, -, -⟩
  linarith

/-- For every `b ≥ 3` some admissible `λ` lies in the regular gap: `λ = -1/2` for `b = 3`,
`λ = -1/√b` (the negative threshold itself) for `b ≥ 4`. -/
theorem gapReg_nonempty (b : ℕ) (hb : 3 ≤ b) :
    ∃ lam : ℝ, OAI.ThreeState.Admissible lam ∧ InGapReg b lam := by
  rcases Nat.lt_or_ge b 4 with h4 | h4
  · have hb3 : b = 3 := by omega
    subst hb3
    refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, ?_, ?_, ?_⟩ <;>
      norm_num [abs_of_neg]
  · have hbR : (4 : ℝ) ≤ b := by exact_mod_cast h4
    have hpos : (0 : ℝ) < b := by linarith
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hpos.le
    have hs2 : 2 ≤ Real.sqrt b := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hbR
    have hl2 : (Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹ * b = 1 := by
      field_simp; linarith [hsq]
    refine ⟨-(Real.sqrt b)⁻¹, ⟨?_, ?_⟩, hb, ?_, ?_, ?_, ?_⟩
    · have : (Real.sqrt b)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs2
      linarith
    · have := inv_pos.mpr hs; linarith
    · have := inv_pos.mpr hs; linarith
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hs)]
      rw [show (b : ℝ) * (Real.sqrt b)⁻¹ = Real.sqrt b by
        field_simp; linarith [hsq]]
      linarith
    · nlinarith [hl2]
    · nlinarith [hl2]

/-- For every `d > 2` some admissible `λ` lies in the Poisson gap: `λ = -1/2` for `d ≤ 4`,
`λ = -1/√d` for `d > 4`. -/
theorem gapPoi_nonempty (d : ℝ) (hd : 2 < d) :
    ∃ lam : ℝ, OAI.ThreeState.Admissible lam ∧ InGapPoi d lam := by
  rcases le_or_gt d 4 with h4 | h4
  · refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, hd, by norm_num, ?_, ?_, ?_⟩ <;>
      norm_num [abs_of_neg] <;> linarith
  · have hpos : (0 : ℝ) < d := by linarith
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hpos.le
    have hs2 : 2 ≤ Real.sqrt d := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4.le
    have hl2 : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * d = 1 := by
      field_simp; linarith [hsq]
    refine ⟨-(Real.sqrt d)⁻¹, ⟨?_, ?_⟩, hd, ?_, ?_, ?_, ?_⟩
    · have : (Real.sqrt d)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs2
      linarith
    · have := inv_pos.mpr hs; linarith
    · have := inv_pos.mpr hs; linarith
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hs)]
      rw [show d * (Real.sqrt d)⁻¹ = Real.sqrt d by
        field_simp; linarith [hsq]]
      linarith
    · nlinarith [hl2]
    · nlinarith [hl2]

end ThreeStateGap

#print axioms ThreeStateGap.subcritReg_iff_gap
#print axioms ThreeStateGap.subcritPoi_iff_gap
#print axioms ThreeStateGap.three_coloring_in_gapReg
#print axioms ThreeStateGap.three_coloring_in_gapPoi
#print axioms ThreeStateGap.gapReg_empty_two
#print axioms ThreeStateGap.gapPoi_empty_le_two
#print axioms ThreeStateGap.gapReg_nonempty
#print axioms ThreeStateGap.gapPoi_nonempty
