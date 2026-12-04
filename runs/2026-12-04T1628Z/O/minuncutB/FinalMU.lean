import Closure.MinUncutBGlue
import Closure.MinUncutBOut

/-!
# O155 reader B's `reading_minuncut_main`, closed modulo the frozen Min-UnCut theorem (compiled here)

`MinUncutB.closure_B_minuncut_main` (`GlueMU.lean`) with the output converter `MinUncutB.outConv` (`Out.lean`:
frozen `Output.bits` to reader B's `encGraph ++ encNat threshold`, time `50|w| + 41`). The only hypothesis left is a
frozen `MinUncut.Reduction`; `BindMU.lean` supplies OpenAI's `OAI.MinUncut.main`.
-/

namespace MinUncutB

/-- **Reader B's Min-UnCut thm:main from any frozen reduction, every machine built.** -/
theorem reading_B_of_reduction (R : OAI.MinUncut.Reduction) : type_of% @ReaderB.reading_minuncut_main :=
  closure_B_minuncut_main R outConv

end MinUncutB

#print axioms MinUncutB.reading_B_of_reduction
