import Closure.MCAGlue
import Closure.MCEGen5

/-!
# O155 reader A's `reading_maxcut_gap` CLOSED from OpenAI's library (binding; run 2026-12-05T0228Z)

`MCB.closure_A_of_gen` (`GlueA.lean`) applied to the edge-list generator `MCB.genEComp false` (`GenE5.lean`).
-/

namespace MCB

/-- **Closed.** Reader A's thm:gap of the Max-Cut paper. -/
theorem closure_A_reading_maxcut_gap : type_of% @ReaderA.reading_maxcut_gap :=
  closure_A_of_gen (genEComp false) (genEComp_fin false)

end MCB

#print axioms MCB.closure_A_reading_maxcut_gap
