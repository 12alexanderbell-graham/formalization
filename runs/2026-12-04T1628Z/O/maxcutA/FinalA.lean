import Closure.MaxCutAGlue
import Closure.MaxCutAP2
import Closure.MaxCutANorm
import Closure.MaxCutBChk

/-!
# O155 reader A's `reading_maxcut_main`, closed modulo the frozen theorem and Cook–Levin

`MaxCutA.closure_A_maxcut_main` (`GlueA.lean`, run 2026-12-04T1428Z) with the three machines supplied: the converter
`MaxCutA.conv` (pass 1 and pass 2: frozen adjacency table to reader A's edge list), the normalizer `MaxCutA.norm`
(reader A's answer to a sign vector of length `n`) and reader B's cut checker `MaxCutB.chk`. The only hypotheses left
are OpenAI's frozen `OptimalMaxCut.MainStatement` and `ClosureMaxCut.BridgeA_cookLevin`; `BindA.lean` supplies them.

Fidelity: reader A's simple graphs are only ordered-pair-distinct (curried `Sym2.mk`, reader defect recorded in
run 2026-12-04T1428Z), so the hypothesis on the algorithm covers doubled-edge multigraphs too and this reading is
weaker than the paper's sentence; reader B's closure (`MaxCutBBind`) is the faithful one.
-/

namespace MaxCutA

/-- **Reader A's thm:main from the frozen Max-Cut theorem and Cook–Levin, every machine built.** -/
theorem reading_A_of_main (hmain : OAI.OptimalMaxCut.MainStatement) (hCL : ClosureMaxCut.BridgeA_cookLevin) :
    type_of% @ReaderA.reading_maxcut_main :=
  closure_A_maxcut_main hmain hCL conv norm MaxCutB.chk

end MaxCutA

#print axioms MaxCutA.reading_A_of_main
