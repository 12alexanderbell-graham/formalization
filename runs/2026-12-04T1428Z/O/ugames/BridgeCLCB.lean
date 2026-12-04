import Closure.UGamesNPC
import Closure.MaxCutOpt
import Closure.UGamesBridgeCLC

/-!
# O155: `ClosureMaxCut.BridgeC_cookLevin` proved (binding form, against OpenAI's library)

`UGamesBridgeCLC.bridgeC` applied to `UGamesNPC.cookLevin_C` (replayed in O-cooklevin-bin).
-/

namespace UGamesBridgeCLCB

/-- **`BridgeC_cookLevin` holds: binary 3SAT in reader C's P gives reader C's P = NP.** -/
theorem bridgeC_cookLevin : ClosureMaxCut.BridgeC_cookLevin :=
  UGamesBridgeCLC.bridgeC UGamesNPC.cookLevin_C

end UGamesBridgeCLCB

#print axioms UGamesBridgeCLCB.bridgeC_cookLevin
