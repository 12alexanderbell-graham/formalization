import Closure.MaxCutBGlue
import Closure.MaxCutBConv
import Closure.MaxCutBChk

/-!
# O155 reader B's `reading_maxcut_main`, closed modulo the frozen theorem and Cook–Levin (compiled here)

`MaxCutB.closure_B_maxcut_main` with the two machines supplied: the converter `MaxCutB.conv` (frozen adjacency
table to reader B's upper-triangle `encQ` encoding) and the cut checker `MaxCutB.chk`. The only hypotheses left
are OpenAI's frozen theorem `OptimalMaxCut.MainStatement` and `ClosureMaxCut.BridgeB_cookLevin` (both proved:
OpenAI's `OAI.OptimalMaxCut.main`, replayed in O-ugames-maxcut; `UGamesBridgeCLBB.bridgeB_cookLevin`, line
O-ugames-bridgeb). `Bind.lean` supplies them against OpenAI's library.
-/

namespace MaxCutB

/-- **Reader B's thm:main from the frozen Max-Cut theorem and Cook–Levin, every machine built.** -/
theorem reading_B_of_main (hmain : OAI.OptimalMaxCut.MainStatement) (hCL : ClosureMaxCut.BridgeB_cookLevin) :
    type_of% @ReaderB.reading_maxcut_main :=
  closure_B_maxcut_main hmain hCL conv chk

end MaxCutB

#print axioms MaxCutB.reading_B_of_main
