import Closure.ThreeStateOrderedPoiL
import Closure.ThreeStateAssembleL
import Closure.ThreeStateGap
/-!
# O152 `threestate`: all 16 open readings follow from non-reconstruction on the gap region alone (run 2026-12-18T0827Z)

Every one of the 16 readings of O152 still open on CI (readers A, B, C: threshold, negative side, three-coloring
case, in both models) is proved here from two hypotheses, `ThreeStateGap.GapReg` and `ThreeStateGap.GapPoi`:
non-reconstruction on the region where OpenAI's library proves none (`Gap.lean`: `b ≥ 3` resp. `d > 2`, `λ < 0`,
`d|λ| > 1`, `4dλ² > 1`, `dλ² ≤ 1`). Everything else is machine-checked: the library's `*_in_proved_region`,
`binary_exact_threshold`, `poisson_le_two_exact_threshold` and supercritical theorems, and this repository's
bridges from each reader's model to the library's (runs 2026-12-03T2228Z, 2026-12-04T2028Z; copies importing the
library instead of the comparator challenge: `SupL`, `OrderedL`, `OrderedPoiL`, `LTDefsL` … `AssembleL`).

So the readings are NOT closed: their one unchecked link is `GapReg ∧ GapPoi`, a nonempty region for every
`b ≥ 3` and `d > 2` (`gapReg_nonempty`, `gapPoi_nonempty`) that contains the manuscript's three-coloring case
(`three_coloring_in_gapReg`, `three_coloring_in_gapPoi`). The manuscript claims it; scope document 229 discloses
that non-reconstruction is outside the comparator challenge; the library's own names (`*_in_proved_region`) mark
the region it proves.
-/

open Filter Topology
open scoped ENNReal

namespace ThreeStateGapClosure

open ThreeStateGap

theorem sR (hG : GapReg) : ThreeStateClosure.SubcritReg := subcritReg_iff_gap.2 hG
theorem sP (hG : GapPoi) : ThreeStateClosure.SubcritPoi := subcritPoi_iff_gap.2 hG

/-! ## Reader A -/

theorem gap_A_threshold_regular (hG : GapReg) : type_of% @ReaderA.reading_threshold_regular :=
  ThreeStateClosure.closure_A_threshold_regular ThreeStateOrdered.bridgeA_reg_closure (sR hG)

theorem gap_A_threshold_poisson (hG : GapPoi) : type_of% @ReaderA.reading_threshold_poisson :=
  ThreeStateClosure.closure_A_threshold_poisson ThreeStateOrderedPoi.bridgeA_poi_closure (sP hG)

theorem gap_A_negative_regular (hG : GapReg) : type_of% @ReaderA.reading_negative_regular :=
  ThreeStateClosure.closure_A_negative_regular ThreeStateOrdered.bridgeA_reg_closure (sR hG)

theorem gap_A_negative_poisson (hG : GapPoi) : type_of% @ReaderA.reading_negative_poisson :=
  ThreeStateClosure.closure_A_negative_poisson ThreeStateOrderedPoi.bridgeA_poi_closure (sP hG)

/-! ## Reader B -/

theorem gap_B_RegThreshold (hG : GapReg) : type_of% @ReaderB.readingRegThreshold :=
  ThreeStateClosure.closure_B_RegThreshold ThreeStateOrdered.bridgeB_reg (sR hG)

theorem gap_B_PoiThreshold (hG : GapPoi) : type_of% @ReaderB.readingPoiThreshold :=
  ThreeStateClosure.closure_B_PoiThreshold ThreeStateOrderedPoi.bridgeB_poi (sP hG)

theorem gap_B_RegNegative (hG : GapReg) : type_of% @ReaderB.readingRegNegative :=
  ThreeStateClosure.closure_B_RegNegative ThreeStateOrdered.bridgeB_reg (sR hG)

theorem gap_B_PoiNegative (hG : GapPoi) : type_of% @ReaderB.readingPoiNegative :=
  ThreeStateClosure.closure_B_PoiNegative ThreeStateOrderedPoi.bridgeB_poi (sP hG)

theorem gap_B_RegThreeColoring (hG : GapReg) : type_of% @ReaderB.readingRegThreeColoring :=
  ThreeStateClosure.closure_B_RegThreeColoring ThreeStateOrdered.bridgeB_reg (sR hG)

theorem gap_B_PoiThreeColoring (hG : GapPoi) : type_of% @ReaderB.readingPoiThreeColoring :=
  ThreeStateClosure.closure_B_PoiThreeColoring ThreeStateOrderedPoi.bridgeB_poi (sP hG)

/-! ## Reader C, through reader B's model (`advC_eq_advB`, run 2026-12-04T2028Z) -/

theorem C_reg_eq (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ReaderC.advRegular b lam = fun n => ENNReal.ofReal (ReaderB.adv (ReaderB.regPMF b) lam n) := by
  funext n
  have e : ReaderC.advRegular b lam n = ReaderB.advE (ReaderB.regPMF b) lam n :=
    ThreeStateC.advC_eq_advB (ReaderB.regPMF b) (ThreeStateClosure.regPMF_nonneg b) lam hlam.1 hlam.2 n
  rw [e, ReaderB.adv, ENNReal.ofReal_toReal (ThreeStateClosure.finiteB_reg b hb lam hlam n)]

/-- As `ThreeStateLimit.C_poisson_weight` (run 2026-12-12T0228Z), restated here (that module is not imported). -/
theorem C_poisson_weight (d : ℝ) (hd : 0 ≤ d) :
    (fun k : ℕ => Real.exp (-d) * d ^ k / (k.factorial : ℝ)) = ReaderB.poiPMF d := by
  funext k
  rw [ReaderB.poiPMF, ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal d hd]

theorem C_poi_eq (d : ℝ) (hd : 1 < d) (lam : ℝ) (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ReaderC.advPoisson d lam = fun n => ENNReal.ofReal (ReaderB.adv (ReaderB.poiPMF d) lam n) := by
  funext n
  have e : ReaderC.advPoisson d lam n = ReaderB.advE (ReaderB.poiPMF d) lam n := by
    unfold ReaderC.advPoisson
    rw [C_poisson_weight d (by linarith)]
    exact ThreeStateC.advC_eq_advB (ReaderB.poiPMF d) (ThreeStateClosure.poiPMF_nonneg d) lam
      hlam.1 hlam.2 n
  rw [e, ReaderB.adv, ENNReal.ofReal_toReal (ThreeStateClosure.finiteB_poi d hd lam hlam n)]

theorem gap_C_regular_threshold (hG : GapReg) : type_of% @ReaderC.regular_threshold := by
  intro b hb lam hlam
  have hB := gap_B_RegThreshold hG b hb lam hlam
  rw [C_reg_eq b hb lam hlam]
  exact ⟨fun hc => ThreeStateClosure.C_recon_of (hB.1 hc),
    fun hc => ThreeStateClosure.C_nonrecon_of (hB.2.1 hc),
    ThreeStateClosure.C_iff_of (fun hc => hB.1 hc) (fun hc => hB.2.1 hc)⟩

theorem gap_C_poisson_threshold (hG : GapPoi) : type_of% @ReaderC.poisson_threshold := by
  intro d hd lam hlam
  have hB := gap_B_PoiThreshold hG d hd lam hlam
  rw [C_poi_eq d hd lam hlam]
  exact ⟨fun hc => ThreeStateClosure.C_recon_of (hB.1 hc),
    fun hc => ThreeStateClosure.C_nonrecon_of (hB.2.1 hc),
    ThreeStateClosure.C_iff_of (fun hc => hB.1 hc) (fun hc => hB.2.1 hc)⟩

theorem gap_C_regular_negative_side (hG : GapReg) : type_of% @ReaderC.regular_negative_side := by
  intro b hb lam hlam
  rw [(gap_C_regular_threshold hG b hb lam ⟨hlam.1, by linarith [hlam.2]⟩).2.2,
    ThreeStateClosure.neg_side_rpow (b : ℝ) (by positivity) lam hlam.1 hlam.2]

theorem gap_C_poisson_negative_side (hG : GapPoi) : type_of% @ReaderC.poisson_negative_side := by
  intro d hd lam hlam
  rw [(gap_C_poisson_threshold hG d hd lam ⟨hlam.1, by linarith [hlam.2]⟩).2.2,
    ThreeStateClosure.neg_side_rpow d (by linarith) lam hlam.1 hlam.2]

theorem gap_C_regular_four_nonrecon (hG : GapReg) : type_of% @ReaderC.regular_four_nonrecon :=
  (gap_C_regular_threshold hG 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

theorem gap_C_poisson_four_nonrecon (hG : GapPoi) : type_of% @ReaderC.poisson_four_nonrecon :=
  (gap_C_poisson_threshold hG 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

end ThreeStateGapClosure

#print axioms ThreeStateGapClosure.gap_A_threshold_regular
#print axioms ThreeStateGapClosure.gap_A_threshold_poisson
#print axioms ThreeStateGapClosure.gap_A_negative_regular
#print axioms ThreeStateGapClosure.gap_A_negative_poisson
#print axioms ThreeStateGapClosure.gap_B_RegThreshold
#print axioms ThreeStateGapClosure.gap_B_PoiThreshold
#print axioms ThreeStateGapClosure.gap_B_RegNegative
#print axioms ThreeStateGapClosure.gap_B_PoiNegative
#print axioms ThreeStateGapClosure.gap_B_RegThreeColoring
#print axioms ThreeStateGapClosure.gap_B_PoiThreeColoring
#print axioms ThreeStateGapClosure.gap_C_regular_threshold
#print axioms ThreeStateGapClosure.gap_C_poisson_threshold
#print axioms ThreeStateGapClosure.gap_C_regular_negative_side
#print axioms ThreeStateGapClosure.gap_C_poisson_negative_side
#print axioms ThreeStateGapClosure.gap_C_regular_four_nonrecon
#print axioms ThreeStateGapClosure.gap_C_poisson_four_nonrecon
