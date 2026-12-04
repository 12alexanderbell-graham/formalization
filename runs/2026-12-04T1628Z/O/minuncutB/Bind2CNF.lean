import Closure.MinUncut2CNFGlue
import Closure.MinUncut2CNFConv
import Closure.MinUncutBBind

/-!
# O155: reader B's `reading_minuncut_2cnf` CLOSED (binding form, against OpenAI's library)

The Min-UnCut paper's corollary cor:min-2cnf-deletion has no Lean statement in OpenAI's release. Reader B's reading
of it (a gap reduction from 3SAT to Min-2CNF-Deletion) follows from reader B's closed Min-UnCut main reading
(`MinUncutBBind`, on OpenAI's `OAI.MinUncut.main`) and the converter `MinUncut2CNF.conv2` (each edge to two
clauses, `optDel (cnfOf G) = optUncut G`).
-/

namespace MinUncut2CNFBind

/-- **Closed.** Reader B's reading of cor:min-2cnf-deletion, on OpenAI's proof plus our machines. -/
theorem closure_B_reading_minuncut_2cnf : type_of% @ReaderB.reading_minuncut_2cnf :=
  MinUncut2CNF.closure_B_minuncut_2cnf MinUncutBBind.closure_B_reading_minuncut_main MinUncut2CNF.conv2

end MinUncut2CNFBind

#print axioms MinUncut2CNFBind.closure_B_reading_minuncut_2cnf
