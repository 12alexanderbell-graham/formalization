import G3.Assembly
import QL.Papers.P03Ranks

/-!
# A5 (`lattices`) paper 3, blind reader G: Theorem C from Anthropic's kernel-checked `theorem_C_detailed`
(run 2026-12-12T0428Z)

`G3.thmC_G` proves blind reader G's `ReaderLat3G.reading_thm_C` from the frozen `QL.P03.Theorem_C_detailed`; here it is
applied to Anthropic's proof `QL.P03.theorem_C_detailed` (`proof/QL/Papers/P03Ranks.lean`). Only this theorem's type has
to be trusted: it is reader G's blind reading.
-/

namespace A5Lat3GThmC

theorem closure_G_thm_C : type_of% @ReaderLat3G.reading_thm_C := G3.thmC_G QL.P03.theorem_C_detailed

end A5Lat3GThmC

#print axioms A5Lat3GThmC.closure_G_thm_C
