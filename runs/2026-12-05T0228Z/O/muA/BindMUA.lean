import Closure.MUAGlue

/-!
# O155: reader A's `reading_minuncut_main` CLOSED (binding form; run 2026-12-05T0228Z)

`MUA.closure_A_minuncut_main` applied to OpenAI's `OAI.MinUncut.main` (this line's target: the challenge's statement,
replaced by OpenAI's proof in the replay).
-/

namespace MUABind

/-- **Closed.** Reader A's reading of the Min-UnCut paper's thm:main. -/
theorem closure_A_reading_minuncut_main : type_of% @ReaderA.reading_minuncut_main :=
  MUA.closure_A_minuncut_main OAI.MinUncut.main.some

end MUABind

#print axioms MUABind.closure_A_reading_minuncut_main
