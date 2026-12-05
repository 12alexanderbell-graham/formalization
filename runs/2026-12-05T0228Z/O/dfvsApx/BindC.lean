import Closure.DFXCGlue

/-!
# O155 reader C's `reading_dfvs_approx` CLOSED (binding; run 2026-12-05T0228Z)

`DFXC.closure_C_dfvs_approx` applied to OpenAI's frozen `DirectedFeedback.main`.
The only non-standard axiom is the challenge stub's `sorryAx` (replaced by OpenAI's proof in the replay).
-/

namespace DFXBind

/-- **Closed.** Reader C's "an `A`-approximation for DFVS gives P = NP". -/
theorem closure_C_reading_dfvs_approx : type_of% @ReaderC.reading_dfvs_approx :=
  DFXC.closure_C_dfvs_approx OAI.DirectedFeedback.main

end DFXBind

#print axioms DFXBind.closure_C_reading_dfvs_approx
