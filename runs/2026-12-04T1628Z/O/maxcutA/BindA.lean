import Closure.MaxCutAFinal
import Closure.UGamesBridgeCLA

/-!
# O155: reader A's `reading_maxcut_main` CLOSED (binding form, against OpenAI's library)

`MaxCutA.reading_A_of_main` applied to OpenAI's `OAI.OptimalMaxCut.main` and to `UGamesBridgeCLA.bridgeA_cookLevin`
(Cook–Levin in reader A's model, from OpenAI's bin-packing library; replayed in O-ugames-bridgea).
-/

namespace MaxCutABind

/-- **Closed.** Reader A's reading of the Max-Cut paper's thm:main ("an α-approximation in polynomial time,
α_GW < α ≤ 1, implies P = NP"), on OpenAI's proofs plus our machines. -/
theorem closure_A_reading_maxcut_main : type_of% @ReaderA.reading_maxcut_main :=
  MaxCutA.reading_A_of_main OAI.OptimalMaxCut.main UGamesBridgeCLA.bridgeA_cookLevin

end MaxCutABind

#print axioms MaxCutABind.closure_A_reading_maxcut_main
