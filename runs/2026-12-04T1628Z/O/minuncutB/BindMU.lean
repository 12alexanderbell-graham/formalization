import Closure.MinUncutBFinal

/-!
# O155: reader B's `reading_minuncut_main` CLOSED (binding form, against OpenAI's library)

`MinUncutB.reading_B_of_reduction` applied to OpenAI's `OAI.MinUncut.main` (this line's target: the challenge's statement, a verified leaf once the replay matches it with OpenAI's proof).
-/

namespace MinUncutBBind

/-- **Closed.** Reader B's reading of the Min-UnCut paper's thm:main (for every `K ≥ 2` a polynomial-time reduction
from 3SAT to Min-UnCut instances with a factor-`K` gap), on OpenAI's proof plus our machines. -/
theorem closure_B_reading_minuncut_main : type_of% @ReaderB.reading_minuncut_main :=
  MinUncutB.reading_B_of_reduction OAI.MinUncut.main.some

end MinUncutBBind

#print axioms MinUncutBBind.closure_B_reading_minuncut_main
