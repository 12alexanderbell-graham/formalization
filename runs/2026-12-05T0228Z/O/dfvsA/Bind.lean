import Closure.DFAGlue

/-!
# O155 reader A's `reading_dfvs_main` CLOSED (binding form, against OpenAI's frozen `DirectedFeedback.main`;
run 2026-12-05T0228Z)
-/

namespace DFVSABind

/-- **Closed.** Reader A's thm:main of the DFVS paper. -/
theorem closure_A_reading_dfvs_main : type_of% @ReaderA.reading_dfvs_main :=
  DFVSA.closure_A_dfvs_main OAI.DirectedFeedback.main

end DFVSABind

#print axioms DFVSABind.closure_A_reading_dfvs_main
