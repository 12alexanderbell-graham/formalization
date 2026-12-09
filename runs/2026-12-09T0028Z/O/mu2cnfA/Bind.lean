import Closure.MU2AClose

/-!
# O155: reader A's `reading_minuncut_2cnf` CLOSED (binding form, against OpenAI's frozen `MinUncut.main`; run 2026-12-09T0028Z)

`MU2A.closure_A_minuncut_2cnf` (decider from the frozen Min-UnCut reduction, `cnfA`, `optDel_le`, `optUncut_le_card`,
the converter `MU2AC.convA`; `VCHB.inP_threeSAT` and Cook–Levin in reader A's model) applied to OpenAI's
`OAI.MinUncut.main` (this line's target; the challenge stub's `sorryAx` is replaced by OpenAI's proof in the replay).
-/

namespace MU2ABind

/-- **Closed.** Reader A's cor:min-2cnf-deletion: for every real `C > 1`, a deterministic polynomial-time
`C`-approximation for minimum 2CNF clause deletion (distinct indices counted) puts reader A's 3SAT in P and implies
`P = NP`. -/
theorem closure_A_reading_minuncut_2cnf : type_of% @ReaderA.reading_minuncut_2cnf :=
  MU2A.closure_A_minuncut_2cnf OAI.MinUncut.main

end MU2ABind

#print axioms MU2ABind.closure_A_reading_minuncut_2cnf
