import Closure.UGBConv
import Closure.UGBGlue

/-!
# O155: reader B's two Unique Games readings CLOSED (binding form, against OpenAI's frozen `theorem11`;
run 2026-12-05T0028Z)

`UGB.closure_B_ugc_conj`, `UGB.closure_B_ugc` (`GlueUG.lean`: the frozen reduction, reader B's input bridge `InB.T`,
the value, simplicity and translation transports, modulo an output converter) applied to OpenAI's
`OAI.UniqueGamesTheorem.theorem11` and the converters `UGB.convConj`, `UGB.convUG` (`ConvUG.lean`).
-/

namespace UGBBind

/-- **Closed.** Reader B's thm:ugc (𝔽₂^s translation games, simple bipartite, completeness `1 - ε`, soundness `δ`). -/
theorem closure_B_reading_ugc : type_of% @ReaderB.reading_ugc :=
  UGB.closure_B_ugc (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGB.convUG

/-- **Closed.** Reader B's "the result resolves the Unique Games Conjecture" (every `ε, δ > 0`, some alphabet
`Fin (q+1)`, arbitrary permutations). -/
theorem closure_B_reading_ugc_conjecture : type_of% @ReaderB.reading_ugc_conjecture :=
  UGB.closure_B_ugc_conj (fun ε δ h1 h2 h3 h4 => OAI.UniqueGamesTheorem.theorem11 ε δ h1 h2 h3 h4) UGB.convConj

end UGBBind

#print axioms UGBBind.closure_B_reading_ugc
#print axioms UGBBind.closure_B_reading_ugc_conjecture
