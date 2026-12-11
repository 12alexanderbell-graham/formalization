import Machine4.Thm13
import QL.Consistency.Turing.Papers

/-!
# A5 (`lattices`) paper 4, reader A: Theorem 1.3 from Anthropic's kernel-checked `easy_turing` (run 2026-12-11T0428Z)

As `ClosureThm12A.lean`, with `QL.P04.End.easy_turing` (Papers.lean:145) and the bridge `Bridge4.ndmin_A`.
Only this theorem's type has to be trusted: it is reader A's blind reading `ReaderLat4A.reading_thm_1_3`.
-/

namespace A5Lat4AThm13

theorem closure_A_thm_1_3 : type_of% @ReaderLat4A.reading_thm_1_3 :=
  Machine4.thm13A_of_easy' (fun c => QL.P04.End.easy_turing c false)

end A5Lat4AThm13

#print axioms A5Lat4AThm13.closure_A_thm_1_3
