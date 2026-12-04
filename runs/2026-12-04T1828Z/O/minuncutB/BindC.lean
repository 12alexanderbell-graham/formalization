import Closure.MinUncutBCFinal
import Closure.UGamesBridgeCLBB

/-!
# O155: reader B's `reading_minuncut_c_approx` CLOSED (binding form, against OpenAI's library)

`MinUncutBC.reading_B_c_approx_of_main` applied to OpenAI's `OAI.MinUncut.main` and to
`UGamesBridgeCLBB.bridgeB_cookLevin` (Cook–Levin in reader B's model, from OpenAI's bin-packing library).
-/

namespace MinUncutBCBind

/-- **Closed.** Reader B's reading of the Min-UnCut paper's sentence "a deterministic polynomial-time
`C`-approximation (`C > 1`) would imply `P = NP`" (no Lean statement in the release), on OpenAI's proofs plus our
machines. -/
theorem closure_B_reading_minuncut_c_approx : type_of% @ReaderB.reading_minuncut_c_approx :=
  MinUncutBC.reading_B_c_approx_of_main OAI.MinUncut.main UGamesBridgeCLBB.bridgeB_cookLevin

end MinUncutBCBind

#print axioms MinUncutBCBind.closure_B_reading_minuncut_c_approx
