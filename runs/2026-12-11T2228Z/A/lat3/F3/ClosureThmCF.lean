import F3.Assembly
import QL.Papers.P03Ranks

/-!
# A5 (`lattices`) paper 3, blind reader F: Theorem C from Anthropic's kernel-checked `theorem_C` (run 2026-12-11T2228Z)

`F3.thmC_F` proves blind reader F's `ReaderLat3F.reading_thm_C` from the frozen `QL.P03.Theorem_C`; here it is applied
to Anthropic's proof `QL.P03.theorem_C` (`proof/QL/Papers/P03Ranks.lean`). Only this theorem's type has to be trusted:
it is reader F's blind reading.
-/

namespace A5Lat3FThmC

theorem closure_F_thm_C : type_of% @ReaderLat3F.reading_thm_C := F3.thmC_F QL.P03.theorem_C

end A5Lat3FThmC

#print axioms A5Lat3FThmC.closure_F_thm_C
