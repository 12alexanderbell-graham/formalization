import Closure.MinUncut2CNFHalt
import Closure.MinUncut2CNFRun
import Closure.MinUncut2CNFIface

/-!
# O155 reader B: the graph-to-2CNF converter `MinUncut2CNF.conv2`

The machine of `C2Machine.lean` as a value of `MinUncut2CNF.Conv2`: its function is its output (`outF`, halting on
every word within `263 (|w| + 1)²` steps, `C2Halt.lean`), and on every word `encGraph G ++ encNat k` that output is
`encCNF2 (cnfOf G) ++ encNat k` (`run_valid`, `C2RunA.lean`, `C2RunB.lean`, `C2Run.lean`).
-/

namespace MinUncut2CNF

/-- **The converter**: reader B's graph-and-threshold word to the 2CNF-and-threshold word. -/
noncomputable def conv2 : Conv2 where
  F := outF
  spec G k := outF_eq _ _ _ (run_valid G k).choose_spec
  comp := computable
  fin := computable_finite

end MinUncut2CNF

#print axioms MinUncut2CNF.conv2
