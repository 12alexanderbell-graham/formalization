import Closure.MinUncutB2AFinal
import Closure.UGamesBridgeCLBB

/-!
# O155: reader B's `reading_minuncut_2cnf_approx` CLOSED (binding form, against OpenAI's library)

`MinUncutB2A.reading_B_2cnf_approx_of_main` applied to OpenAI's `OAI.MinUncut.main` and to
`UGamesBridgeCLBB.bridgeB_cookLevin`.
-/

namespace MinUncutB2ABind

/-- **Closed.** Reader B's reading of the Min-UnCut paper's cor:min-2cnf-deletion, second sentence ("a
deterministic polynomial-time `C`-approximation would imply `P = NP`"; no Lean statement in the release), on
OpenAI's proofs plus our machines. -/
theorem closure_B_reading_minuncut_2cnf_approx : type_of% @ReaderB.reading_minuncut_2cnf_approx :=
  MinUncutB2A.reading_B_2cnf_approx_of_main OAI.MinUncut.main UGamesBridgeCLBB.bridgeB_cookLevin

end MinUncutB2ABind

#print axioms MinUncutB2ABind.closure_B_reading_minuncut_2cnf_approx
