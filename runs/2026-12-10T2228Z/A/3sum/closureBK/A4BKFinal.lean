import Challenge.EndStatement
import Closure.A4BKGlue

/-!
# A4 (3sum-apsp), reader B, Corollary 39 from Anthropic's frozen claim (run 2026-12-10T2228Z)

Reader B's clique input lists only the blocks p < q; `A4BKProg` is reader B's compiler (`A4BProg`) with a copy loop
that expands them into Anthropic's layout of all k² blocks (the others 0). `A4BKCore` (a copy of `A4BCore`),
`A4BKFrame` (`zero`, `solve` with the clique copy), `A4BKGlue` (layouts, answer, time).
-/

namespace A4BKFinal

theorem closure_B_cor39_zero : type_of% @ReaderB3S.reading_cor39_zero :=
  A4BK.B_cor39_zero_of ThreeSumApsp.endStatement_corollary_39_zeroWeight

end A4BKFinal

#print axioms A4BKFinal.closure_B_cor39_zero
