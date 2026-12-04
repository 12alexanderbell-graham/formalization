import Closure.MinUncutBCGlue
import Closure.MinUncutBCInT
import Closure.MinUncutBCOutG
import Closure.MinUncutBCChkU

/-!
# O155 reader B's `reading_minuncut_c_approx`, closed modulo the frozen theorem and Cook–Levin (run 2026-12-04T1828Z)

`MinUncutBC.closure_B_minuncut_c_approx` with the three machines supplied: the total input translator `inT K`
(OpenAI's binary-3SAT words to frozen Min-UnCut inputs; malformed words to an unsatisfiable formula), the graph
converter `convG` (frozen `Output.bits` to reader B's `encGraph`, `50|w| + 41` steps) and the uncut checker `chkU K`
(`uncut S ≤ K · threshold`, `(2K + 53)(|u| + 1)³` steps). The only hypotheses left are OpenAI's frozen theorem
`MinUncut.main` and `ClosureMaxCut.BridgeB_cookLevin` (proved: `UGamesBridgeCLBB.bridgeB_cookLevin`, line
O-ugames-bridgeb). `BindC.lean` supplies them against OpenAI's library.
-/

namespace MinUncutBC

/-- **Reader B's "a `C`-approximation for Min-UnCut implies P = NP" from the frozen Min-UnCut theorem and
Cook–Levin, every machine built.** -/
theorem reading_B_c_approx_of_main (hmain : Nonempty OAI.MinUncut.Reduction)
    (hCL : ClosureMaxCut.BridgeB_cookLevin) : type_of% @ReaderB.reading_minuncut_c_approx := by
  obtain ⟨R⟩ := hmain
  exact closure_B_minuncut_c_approx R hCL inT convG chkU

end MinUncutBC

#print axioms MinUncutBC.reading_B_c_approx_of_main
