import Closure.MUXGlueA

/-!
# O155: reader A's `reading_minuncut_approx` CLOSED (binding form; run 2026-12-05T0228Z)

`MUXA.closure_A_minuncut_approx` applied to OpenAI's frozen `OAI.MinUncut.main` (the stub's `sorryAx` is replaced by
OpenAI's proof in the replay). Cook–Levin in reader A's model is `UGamesBridgeCLA.bridgeA_cookLevin` (proved).
-/

namespace MUXABind

/-- **Closed.** Reader A's "a deterministic polynomial-time `C`-approximation for Min-UnCut (`C > 1`) would imply
`P = NP`". -/
theorem closure_A_reading_minuncut_approx : type_of% @ReaderA.reading_minuncut_approx :=
  MUXA.closure_A_minuncut_approx OAI.MinUncut.main

end MUXABind

#print axioms MUXABind.closure_A_reading_minuncut_approx
