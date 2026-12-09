import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BPieces
import Closure.BGood
import Closure.BClosureC
import Closure.ATorus
import Closure.AClauseA
import Closure.AClauseIII
import Closure.ACollA
import Closure.ARenorm

/-!
# O160: OpenAI's frozen statement implies blind reader A's reading (run 2026-12-09T1828Z)

Same objects as for reader C (`BClosureC`), on reader A's periodic lift `EuclideanSpace ℝ (Fin 3)`:
`FA t x v = Ft t (torusProjection x, v)`, `F0A x v = g₀ (torusProjection x, v)`. Reader A's
distinctness (`∃ t ≥ 0`) is weaker than the frozen one (`t ∈ [0,T]`); only this direction is claimed.
-/

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness

namespace ClosureBz.ClosureA

/-- Reader A's statement, as the type of reader A's theorem. -/
abbrev ReaderAStmt : Prop := type_of% @ReaderBzA.reading_main

theorem admissibleA_of {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) {g₀ : Density} (hgm : Measurable g₀)
    (hg0 : ∀ z, 0 ≤ g₀ z) (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzA.Admissible (fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v))
      (fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) := by
  obtain ⟨h1, h2, h3⟩ := AClauseA.admissible_head hFm hF0
  exact ⟨h1, h2, h3, AClauseA.clauseI hA hF0 hFe hgf,
    ACollA.clauseII_of hA hFm hF0 hFe _ (ARenorm.renorm_clauseA hA hFm hF0 hFe hgm hg0 hgf),
    AClauseIII.clauseIII hA hFm hFe hgf⟩

/-- **O160, frozen ⇒ reader A.** -/
theorem readerA_of_frozen : ClosureC.FrozenStmt → ReaderAStmt := by
  rintro ⟨f₀, hb, F, G, T, hAF, hAG, hSF, hSG, hd⟩
  obtain ⟨g₀, hgm, hg0, hgR, hgf⟩ := Pieces.datum_rep hAF.datum hb
  obtain ⟨Ft, hFm, hF0, hFe⟩ := Good.good_rep hAF
  obtain ⟨Gt, hGm, hG0, hGe⟩ := Good.good_rep hAG
  obtain ⟨d1, d2⟩ := AClauseA.datum_clauses hAF hgm hg0 hgR hgf
  exact ⟨_, d1, d2, _, _, admissibleA_of hAF hFm hF0 hFe hgm hg0 hgf,
    admissibleA_of hAG hGm hG0 hGe hgm hg0 hgf, AClauseA.distinct hFe hGe T hd, T,
    hSF.positive_time, AClauseA.strong hFm hFe T hSF, AClauseA.strong hGm hGe T hSG,
    ACollA.gainLossIntegrable hAF hFm hF0 hFe T hSF,
    ACollA.gainLossIntegrable hAG hGm hG0 hGe T hSG⟩

end ClosureBz.ClosureA

#print axioms ClosureBz.ClosureA.admissibleA_of
#print axioms ClosureBz.ClosureA.readerA_of_frozen
