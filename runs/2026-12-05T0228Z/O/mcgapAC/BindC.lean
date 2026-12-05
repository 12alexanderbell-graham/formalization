import Closure.MCCGlue
import Closure.MCEGen5

/-!
# O155 reader C's `reading_maxcut_gap` CLOSED from OpenAI's library (binding; run 2026-12-05T0228Z)

`MCB.closure_C_of_gen` (`CGlue.lean`) applied to the edge-list generator `MCB.genEComp true` (`GenE5.lean`).
-/

namespace MCB

/-- **Closed.** Reader C's thm:gap of the Max-Cut paper. -/
theorem closure_C_reading_maxcut_gap : type_of% @ReaderC.reading_maxcut_gap :=
  closure_C_of_gen (genEComp true) (genEComp_fin true)

end MCB

#print axioms MCB.closure_C_reading_maxcut_gap
