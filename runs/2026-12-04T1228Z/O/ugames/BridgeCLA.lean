import Closure.UGamesNP
import Closure.MaxCutOpt
import Closure.UGamesBridgeCL

/-!
# O155: `ClosureMaxCut.BridgeA_cookLevin` proved (binding form, against OpenAI's library)

`UGamesBridgeCL.bridgeA` applied to `UGamesNP.cookLevin_A` (OpenAI's own Cook–Levin with `PairCode`, replayed in
O-cooklevin). Reader A's `reading_maxcut_main` still needs bridge (ii) of `ClosureOptimalMaxCut` (the decider
composed from the frozen reduction, the translation of the adjacency table and the evaluation of the returned cut).
-/

namespace UGamesBridgeCLA

/-- **`BridgeA_cookLevin` holds: binary 3SAT in reader A's P gives reader A's P = NP.** -/
theorem bridgeA_cookLevin : ClosureMaxCut.BridgeA_cookLevin :=
  UGamesBridgeCL.bridgeA UGamesNP.cookLevin_A

end UGamesBridgeCLA

#print axioms UGamesBridgeCLA.bridgeA_cookLevin
