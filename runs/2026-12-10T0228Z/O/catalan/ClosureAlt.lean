import Mathlib
import Readings.Catalan
import ComparatorChallenges.Catalan
import Closure.Catalan

/-! # Target O, family O2 (Catalan's constant is irrational): reader C's `reading_alt` (run 2026-12-10T0228Z).

The statement-level coverage sweep (48453812054, job `coverage (O-catalan)`) counted 7/8: reader C proved
`reading_alt : Irrational (dirichletBeta 2)` in the readings file from its own `sorry`'d `reading`, so the claim
reaches `sorryAx`, and no closure named it (the text count of run 2026-11-27T0628Z skipped it as a reader's lemma).
Closed here from OpenAI's frozen statement, taken with `type_of%`, never retyped. -/

namespace TargetO.CatalanAlt

theorem C_reading_alt : (type_of% @OAI.InternalCatalan.catalan_irrational) ↔
    (type_of% @ReaderC.reading_alt) := by
  show _ ↔ Irrational (ReaderC.dirichletBeta 2)
  rw [ReaderC.dirichletBeta_two]
  exact TargetO.Catalan.C_reading

end TargetO.CatalanAlt

#print axioms TargetO.CatalanAlt.C_reading_alt
