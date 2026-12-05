import Closure.DFVSBFinal
import Closure.DFConv

/-!
# O155: reader B's two DFVS readings CLOSED (binding form, against OpenAI's library; run 2026-12-04T2228Z)

`DFVSB.reading_B_dfvs_main_of` and `DFVSB.reading_B_dfvs_approx_of` (run 2026-12-04T2028Z, `FinalD.lean`: OpenAI's
`OAI.DirectedFeedback.main` and the checker `DFVSB.chk`, modulo one output converter each) applied to the converters
`DFConv.convGK`, `DFConv.convG` (`DConv.lean`: frozen `GapInstance.bits` to reader B's `encDigraph (toD G)`
(`++ encNat k`), at most `1000 (|w| + 3)^4` steps on every word).
-/

namespace DFVSBBind

/-- **Closed.** Reader B's thm:main of the DFVS paper. -/
theorem closure_B_reading_dfvs_main : type_of% @ReaderB.reading_dfvs_main :=
  DFVSB.reading_B_dfvs_main_of ⟨DFConv.convGK⟩

/-- **Closed.** Reader B's "an A-approximation algorithm for DFVS would give P = NP". -/
theorem closure_B_reading_dfvs_approx : type_of% @ReaderB.reading_dfvs_approx :=
  DFVSB.reading_B_dfvs_approx_of ⟨DFConv.convG⟩

end DFVSBBind

#print axioms DFVSBBind.closure_B_reading_dfvs_main
#print axioms DFVSBBind.closure_B_reading_dfvs_approx
