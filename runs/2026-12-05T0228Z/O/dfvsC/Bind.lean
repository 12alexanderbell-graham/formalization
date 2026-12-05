import Closure.DFCGlue

/-!
# O155 reader C's `reading_dfvs_main` CLOSED (binding form, against OpenAI's frozen `DirectedFeedback.main`;
run 2026-12-05T0228Z)
-/

namespace DFCBind

/-- **Closed.** Reader C's thm:main of the DFVS paper. -/
theorem closure_C_reading_dfvs_main : type_of% @ReaderC.reading_dfvs_main :=
  DFC.closure_C_dfvs_main OAI.DirectedFeedback.main

end DFCBind

#print axioms DFCBind.closure_C_reading_dfvs_main
