import Closure.DFVSBGlue
import Closure.DFVSBChk

/-!
# O155 reader B's DFVS readings against OpenAI's library, modulo one converter each (run 2026-12-04T2028Z)

Applied to OpenAI's `OAI.DirectedFeedback.main` (the target of the replay line) and the built checker
`DFVSB.chk`, reader B's two DFVS readings need only the output converter, stated as named Props:
* `ConvGKExists`: a polynomial-time finite-alphabet machine taking the frozen gap-instance word
  `natBits k ++ Digraph.bits G` to reader B's `encDigraph (toD G) ++ encNat k`;
* `ConvGExists`: the same without `encNat k`.
Both are true machine-construction facts (unary vertex and arc lists to a binary `n` and the `n × n` adjacency
table), not built yet. Everything else (NP bridge, DFVS of the two digraph models, gap arithmetic, P ⊆ NP in
reader B's model, checker) is proved.
-/

namespace DFVSB

/-- Missing machine for `reading_dfvs_main`. -/
def ConvGKExists : Prop := Nonempty ConvGK

/-- Missing machine for `reading_dfvs_approx`. -/
def ConvGExists : Prop := Nonempty ConvG

/-- **Reader B's thm:main of the DFVS paper**, from OpenAI's `main`, modulo the converter. -/
theorem reading_B_dfvs_main_of (h : ConvGKExists) : type_of% @ReaderB.reading_dfvs_main :=
  closure_B_dfvs_main OAI.DirectedFeedback.main h.some

/-- **Reader B's "an A-approximation for DFVS gives P = NP"**, from OpenAI's `main`, modulo the converter. -/
theorem reading_B_dfvs_approx_of (h : ConvGExists) : type_of% @ReaderB.reading_dfvs_approx :=
  closure_B_dfvs_approx OAI.DirectedFeedback.main h.some chk

end DFVSB

#print axioms DFVSB.reading_B_dfvs_main_of
#print axioms DFVSB.reading_B_dfvs_approx_of
