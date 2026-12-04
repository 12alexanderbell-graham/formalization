import Closure.MinUncutB2AGlue
import Closure.MinUncutBCInT
import Closure.MinUncutBCOutG
import Closure.MinUncutB2AConv2G
import Closure.MinUncutB2APop

/-!
# O155 reader B's `reading_minuncut_2cnf_approx`, closed modulo the frozen theorem and Cook–Levin (run 2026-12-04T1828Z)

`MinUncutB2A.closure_B_minuncut_2cnf_approx` with the machines supplied: `MinUncutBC.inT`, `MinUncutBC.convG`,
`MinUncutB2A.conv2G` (run 1628Z's 2CNF converter on bare graph words, `263(|w|+1)²`) and `MinUncutB2A.popChk`
(swap, the threshold reader, count and compare). Hypotheses left: OpenAI's `MinUncut.main` and
`ClosureMaxCut.BridgeB_cookLevin`; `Bind2A.lean` supplies both.
-/

namespace MinUncutB2A

/-- **Reader B's "a `C`-approximation for Min-2CNF-Deletion implies P = NP" from the frozen Min-UnCut theorem and
Cook–Levin, every machine built.** -/
theorem reading_B_2cnf_approx_of_main (hmain : Nonempty OAI.MinUncut.Reduction)
    (hCL : ClosureMaxCut.BridgeB_cookLevin) : type_of% @ReaderB.reading_minuncut_2cnf_approx := by
  obtain ⟨R⟩ := hmain
  exact closure_B_minuncut_2cnf_approx R hCL MinUncutBC.inT MinUncutBC.convG conv2G popChk

end MinUncutB2A

#print axioms MinUncutB2A.reading_B_2cnf_approx_of_main
