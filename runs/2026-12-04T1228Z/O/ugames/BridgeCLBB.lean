import Closure.UGamesNP
import Closure.MaxCutOpt
import Closure.UGamesBridgeCLB

/-!
# O155: `ClosureMaxCut.BridgeB_cookLevin` proved (binding form, against OpenAI's library)

`UGamesBridgeCLB.bridgeB` applied to `UGamesNP.cookLevin_B` (replayed in O-cooklevin).
-/

namespace UGamesBridgeCLBB

/-- **`BridgeB_cookLevin` holds: binary 3SAT in reader B's P gives reader B's P = NP.** -/
theorem bridgeB_cookLevin : ClosureMaxCut.BridgeB_cookLevin :=
  UGamesBridgeCLB.bridgeB UGamesNP.cookLevin_B

end UGamesBridgeCLBB

#print axioms UGamesBridgeCLBB.bridgeB_cookLevin
