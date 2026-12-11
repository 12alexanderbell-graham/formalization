import Machine4.Thm12B
import QL.Consistency.Turing.Papers

/-!
# A5 (`lattices`) paper 4, reader B: Theorem 1.2 from Anthropic's kernel-checked `main_turing` (run 2026-12-11T0828Z)

Anthropic's own proof contains Theorem 1.2 for probabilistic oracle Turing machines (`QL.P04.End.main_turing`,
`proof/QL/Consistency/Turing/Papers.lean`), an untrusted but kernel-checked theorem of the outside project. Its machine
is compiled into reader B's machine (`Machine4.anth_to_otmB_enc`: Anthropic's k + 3 two-way tapes, coins drawn up
front and calls that replace the query tape, onto reader B's one two-way work tape over five symbols, fresh coins and
an `ask` that blanks the query tape; Anthropic's input and query strings translated from and to reader B's encodings),
and the meaning links are the bridges `Bridge4.lambda1_B`/`ndmin_B`, `Bridge4.lwe_B`. Only this theorem's type has to
be trusted: it is reader B's blind reading `ReaderLat4B.reading_thm_1_2`.
-/

namespace A5Lat4BThm12

theorem closure_B_thm_1_2 : type_of% @ReaderLat4B.reading_thm_1_2 :=
  Machine4.thm12B_of_main' (fun c => QL.P04.End.main_turing c false)

end A5Lat4BThm12

#print axioms A5Lat4BThm12.closure_B_thm_1_2
