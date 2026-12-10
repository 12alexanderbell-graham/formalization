import Challenge
import Closure.ETHCClosure

/-!
Reader C's reading of "ETH is false" (`runs/2026-12-10T1228Z/A/eth/C/reading.lean`) stated outright and proved
from Anthropic's frozen `MainResults.ethIsFalse` (run 2026-12-10T1628Z). The machine: reader C's word is translated
by `ETHCTrans.tmT` (a stack machine, time at most 30 (n+1)² (m+1)) into the frozen word `encClauses 3 φ`, then the
frozen decider runs; `ETHCClosure.C_eth_of` carries the time bound.
-/

namespace ETHCFinal

theorem closure_C_eth : type_of% @ReaderETHC.reading_eth_false :=
  ETHCClosure.C_eth_of MainResults.ethIsFalse

end ETHCFinal

#print axioms ETHCFinal.closure_C_eth
