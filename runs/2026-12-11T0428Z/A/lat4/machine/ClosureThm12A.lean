import Machine4.Thm12
import QL.Consistency.Turing.Papers

/-!
# A5 (`lattices`) paper 4, reader A: Theorem 1.2 from Anthropic's kernel-checked `main_turing` (run 2026-12-11T0428Z)

Anthropic's own proof contains Theorem 1.2 for probabilistic oracle Turing machines (`QL.P04.End.main_turing`,
`proof/QL/Consistency/Turing/Papers.lean`), an untrusted but kernel-checked theorem of the outside project. Its
machine is compiled into reader A's machine (`Machine4.anth_to_potm_enc`: Anthropic's k + 3 two-way tapes, coins drawn
up front, and oracle calls that replace the query tape, onto reader A's one work tape, fresh coins and a coin per
call; Anthropic's input and query strings translated from and to reader A's encodings), and the meaning links
(λ₁, the LWE advantage) are the bridges `Bridge4.lambda1_A`, `Bridge4.lwe_A`. Only this theorem's type has to be
trusted: it is reader A's blind reading `ReaderLat4A.reading_thm_1_2`.
-/

namespace A5Lat4AThm12

theorem closure_A_thm_1_2 : type_of% @ReaderLat4A.reading_thm_1_2 :=
  Machine4.thm12A_of_main' (fun c => QL.P04.End.main_turing c false)

end A5Lat4AThm12

#print axioms A5Lat4AThm12.closure_A_thm_1_2
