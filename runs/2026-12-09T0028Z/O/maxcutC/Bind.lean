import Closure.MaxCutCGlue

/-!
# O155: reader C's `reading_maxcut_main` CLOSED (binding form, against OpenAI's library; run 2026-12-09T0028Z)

`MaxCutC.closure_C_maxcut_main` applied to OpenAI's `OAI.OptimalMaxCut.main` (the challenge stub's `sorryAx` is
replaced by OpenAI's proof in the replay). Cook–Levin in reader C's model is `UGamesBridgeCLCB.bridgeC_cookLevin`
(proved, from OpenAI's bin-packing library).

Fidelity: reader C's `VGraph.WF` only asks for distinct ORDERED edge pairs (curried `Sym2.mk`, reader defect recorded
for readers A and C), so the hypothesis on the algorithm is stronger than the paper's and this reading is weaker than
the paper's sentence; reader B's closure (`MaxCutBBind`) is the faithful one.
-/

namespace MaxCutCBind

/-- **Closed.** Reader C's reading of the Max-Cut paper's thm:main ("an α-approximation in polynomial time,
α_GW < α ≤ 1, implies P = NP"), on OpenAI's proofs plus our machines. -/
theorem closure_C_reading_maxcut_main : type_of% @ReaderC.reading_maxcut_main :=
  MaxCutC.closure_C_maxcut_main OAI.OptimalMaxCut.main

end MaxCutCBind

#print axioms MaxCutCBind.closure_C_reading_maxcut_main
