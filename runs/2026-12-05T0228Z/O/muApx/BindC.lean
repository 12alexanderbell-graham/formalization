import Closure.MUXGlueC

/-!
# O155: reader C's `reading_minuncut_C` CLOSED (binding form; run 2026-12-05T0228Z)

`MUX.closure_C_minuncut_C` applied to OpenAI's frozen `OAI.MinUncut.main` (the stub's `sorryAx` is replaced by OpenAI's
proof in the replay). Cook–Levin in reader C's model is `UGamesBridgeCLCB.bridgeC_cookLevin` (proved).
-/

namespace MUXBind

/-- **Closed.** Reader C's "a deterministic polynomial-time `C`-approximation for Min-UnCut (`C > 1`) would imply
`P = NP`". -/
theorem closure_C_reading_minuncut_C : type_of% @ReaderC.reading_minuncut_C :=
  MUX.closure_C_minuncut_C OAI.MinUncut.main

end MUXBind

#print axioms MUXBind.closure_C_reading_minuncut_C
