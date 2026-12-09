import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BClosureC
import Closure.B2Head
import Closure.B2III
import Closure.B2Coll
import Closure.B2Renorm

/-!
# O160: OpenAI's frozen statement implies blind reader B2's reading (run 2026-12-09T1828Z)

Reader B2 replaced the vacuous reader B. Objects as for reader C (same positions `Fin 3 → ℝ`):
`FB t p = Ft t (liftP p)`, `F0B p = g₀ (liftP p)`.
-/

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness

namespace ClosureBz.ClosureB2

/-- Reader B2's statement, as the type of reader B2's theorem. -/
abbrev ReaderB2Stmt : Prop := type_of% @ReaderBzB2.reading_main

theorem admissibleB2_of {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzB2.Admissible (fun p => g₀ (ClosureBz.Torus.liftP p))
      (fun t p => Ft t (ClosureBz.Torus.liftP p)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := B2Head.admissible_head hA hFm hF0 hFe hgf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, B2Coll.collision_integrable hA hFm hF0 hFe,
    B2Renorm.renorm_clauseB2 hA hFm hF0 hFe hgf, B2III.clauseIII hA hFm hF0 hFe hgf⟩

/-- **O160, frozen ⇒ reader B2.** -/
theorem readerB2_of_frozen : ClosureC.FrozenStmt → ReaderB2Stmt := by
  rintro ⟨f₀, hb, F, G, T, hAF, hAG, hSF, hSG, hd⟩
  obtain ⟨g₀, hgm, hg0, hgR, hgf⟩ := Pieces.datum_rep hAF.datum hb
  obtain ⟨Ft, hFm, hF0, hFe⟩ := Good.good_rep hAF
  obtain ⟨Gt, hGm, hG0, hGe⟩ := Good.good_rep hAG
  exact ⟨_, B2Head.datumOK hAF hgm hg0 hgR hgf, _, _,
    admissibleB2_of hAF hFm hF0 hFe hgf, admissibleB2_of hAG hGm hG0 hGe hgf,
    B2Head.distinct hFe hGe T hd, T, hSF.positive_time,
    B2Head.strong hFm hFe T hSF, B2Head.strong hGm hGe T hSG,
    B2Coll.gainLossInt hAF hFm hF0 hFe T hSF, B2Coll.gainLossInt hAG hGm hG0 hGe T hSG⟩

end ClosureBz.ClosureB2

#print axioms ClosureBz.ClosureB2.admissibleB2_of
#print axioms ClosureBz.ClosureB2.readerB2_of_frozen
