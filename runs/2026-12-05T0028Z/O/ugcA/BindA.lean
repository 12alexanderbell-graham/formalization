import Closure.UGAIn
import Closure.UGAConv
import Closure.UGAGlue

/-!
# O155: reader A's two Unique Games readings CLOSED (binding form, against OpenAI's frozen `theorem11`;
run 2026-12-05T0028Z)

`UGA.closure_A_ugc_conj`, `UGA.closure_A_ugc` (`GlueA.lean`) applied to OpenAI's `OAI.UniqueGamesTheorem.theorem11`,
reader A's input bridge `UGA.inA` (`InA.lean`) and the converters `UGA.convAConj`, `UGA.convA` (`ConvA.lean`).
Run 0628Z's named bridge `ClosureUGT.BridgeA_ugc` is no longer needed.
-/

namespace UGABind

/-- **Closed.** Reader A's thm:ugc. -/
theorem closure_A_reading_ugc : type_of% @ReaderA.reading_ugc :=
  UGA.closure_A_ugc (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGA.inA UGA.convA

/-- **Closed.** Reader A's "the result resolves the Unique Games Conjecture". -/
theorem closure_A_reading_ugc_conjecture : type_of% @ReaderA.reading_ugc_conjecture :=
  UGA.closure_A_ugc_conj (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGA.inA
    UGA.convAConj

end UGABind

#print axioms UGABind.closure_A_reading_ugc
#print axioms UGABind.closure_A_reading_ugc_conjecture
