import Closure.UGCIn
import Closure.UGCConv
import Closure.UGCGlue

/-!
# O155: reader C's two Unique Games readings CLOSED (binding form, against OpenAI's frozen `theorem11`;
run 2026-12-05T0028Z)

`UGC.closure_C_ugc`, `UGC.closure_C_ugc_conj` (`GlueC.lean`) applied to OpenAI's `OAI.UniqueGamesTheorem.theorem11`,
reader C's input bridge `UGC.inC` (`InC.lean`) and the converter `UGC.convC` (`ConvC.lean`).
-/

namespace UGCBind

/-- **Closed.** Reader C's thm:ugc. -/
theorem closure_C_reading_ugc : type_of% @ReaderC.reading_ugc :=
  UGC.closure_C_ugc (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGC.inC UGC.convC

/-- **Closed.** Reader C's "the result resolves the Unique Games Conjecture". -/
theorem closure_C_reading_ugc_conjecture : type_of% @ReaderC.reading_ugc_conjecture :=
  UGC.closure_C_ugc_conj (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGC.inC
    UGC.convC

end UGCBind

#print axioms UGCBind.closure_C_reading_ugc
#print axioms UGCBind.closure_C_reading_ugc_conjecture
