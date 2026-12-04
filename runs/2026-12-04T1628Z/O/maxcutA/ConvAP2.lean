import Closure.MaxCutAP2Halt
import Closure.MaxCutAP2Run
import Closure.MaxCutAConvAssemble

/-!
# O155 reader A: pass 2 built, so reader A's converter `MaxCutA.conv` exists

`MaxCutAP2.pass2`: the pass-2 machine (`ConvAP2Machine.lean`) as a value of `MaxCutAConv.Pass2`: its function is its
output (`outF`, halting on every word within `51 (|w| + 1)²` steps, `ConvAP2Halt.lean`), and on every pass-1 output
`p1Out G` that output is reader A's `encSGraph (toS G)` (`run_valid`, `ConvAP2Run*.lean`). Composed with pass 1
(`convOfPass2`), this is reader A's converter interface `MaxCutA.ConvA`: frozen `G.bits` to reader A's edge list of
the same graph, polynomial on every word.
-/

namespace MaxCutAP2

/-- **Pass 2**, the last machine of reader A's converter. -/
noncomputable def pass2 : MaxCutAConv.Pass2 where
  F := outF
  spec G := outF_eq _ _ _ (run_valid G).choose_spec
  comp := computable
  fin := computable_finite

end MaxCutAP2

namespace MaxCutA

/-- **Reader A's converter**: pass 1 then pass 2. -/
noncomputable def conv : ConvA := MaxCutAConv.convOfPass2 MaxCutAP2.pass2

end MaxCutA

#print axioms MaxCutAP2.pass2
#print axioms MaxCutA.conv
