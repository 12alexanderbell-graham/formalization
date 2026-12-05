import Closure.MUCGlue

/-!
# O155: reader C's `reading_minuncut_main` CLOSED (binding form, against OpenAI's frozen `MinUncut.main`; run 2026-12-05T0228Z)

`MUC.closure_C_minuncut_main` applied to OpenAI's `OAI.MinUncut.main` (this line's target: the challenge statement,
replaced by OpenAI's proof in the replay).
-/

namespace MUCBind

/-- **Closed.** Reader C's thm:main of Min-UnCut (for every `K ≥ 2` a polynomial-time reduction from 3SAT to pairs
`(G, k)` with `k ≥ 1`, a factor-`K` gap and polynomial output length). -/
theorem closure_C_reading_minuncut_main : type_of% @ReaderC.reading_minuncut_main :=
  MUC.closure_C_minuncut_main OAI.MinUncut.main.some

end MUCBind

#print axioms MUCBind.closure_C_reading_minuncut_main
