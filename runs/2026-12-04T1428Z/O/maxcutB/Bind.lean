import Closure.MaxCutBFinal
import Closure.UGamesBridgeCLBB

/-!
# O155: reader B's `reading_maxcut_main` CLOSED (binding form, against OpenAI's library)

`MaxCutB.reading_B_of_main` applied to OpenAI's `OAI.OptimalMaxCut.main` and to
`UGamesBridgeCLBB.bridgeB_cookLevin` (Cook–Levin in reader B's model, from OpenAI's bin-packing library).
-/

namespace MaxCutBBind

/-- **Closed.** Reader B's reading of the Max-Cut paper's thm:main ("an α-approximation in polynomial time,
α_GW < α ≤ 1, implies P = NP"), on OpenAI's proofs plus our machines. -/
theorem closure_B_reading_maxcut_main : type_of% @ReaderB.reading_maxcut_main :=
  MaxCutB.reading_B_of_main OAI.OptimalMaxCut.main UGamesBridgeCLBB.bridgeB_cookLevin

end MaxCutBBind

#print axioms MaxCutBBind.closure_B_reading_maxcut_main
