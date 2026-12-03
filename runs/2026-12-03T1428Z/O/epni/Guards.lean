import Closure.Epni
import Closure.EpniSummable
import Closure.EpniOutputEnergy

/-!
# O141: run 0828Z's two guard Props on the frozen statement, discharged (run 2026-12-03T1428Z)

`EpniClosure.EntropySummable` and `EpniClosure.OutputFiniteEnergy` are the named Props of the
closure module `Closure.Epni` (run 2026-12-03T0828Z); they say the frozen `entropy` `tsum` is a
genuine sum (never the junk `0`) for finite-energy states, and that the frozen output of two
finite-energy inputs has finite energy. Both are proved here against the closure's own definitions
(by `exact`, so the kernel checks that the restatements in the proof modules are the same Props).
-/

namespace EpniGuards

theorem entropySummable : EpniClosure.EntropySummable := EpniSummable.entropySummable

theorem outputFiniteEnergy : EpniClosure.OutputFiniteEnergy := EpniOrtho.outputFiniteEnergy

end EpniGuards

#print axioms EpniGuards.entropySummable
#print axioms EpniGuards.outputFiniteEnergy
