import Fwd4.Cor14aA
import Rev4.RevFinal
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP
import QL.Papers.P04

/-!
# A5 (`lattices`) paper 4, reader A: Corollary 1.4 (a) from Anthropic's kernel-checked `corollary_1_4a`
(run 2026-12-11T1428Z)

`Fwd4.cor14a_A` proves blind reader A's `ReaderLat4A.reading_cor_1_4a` from the frozen `QL.P04.Corollary_1_4a` and
three facts that are Anthropic's or ours: Anthropic's `QL.Common.PolyOracleProgram.exists_tests` (whose type
`QL.Fwd4ExistsTests` copies; this module checks the copy), `FP` of the constant `0` (`(QL.Poly.const 0).fp`, as in
Anthropic's `moduli_turing`), and run 1228Z's `Rev4.advA_ppt_const`. Only this theorem's type has to be trusted: it is
reader A's blind reading. Built by the replay, which builds Anthropic's `QL.Papers.P04`.
-/

namespace A5Lat4ACor14a

theorem closure_A_cor_1_4a : type_of% @ReaderLat4A.reading_cor_1_4a :=
  fun c hc k hk => Fwd4.cor14a_A QL.P04.corollary_1_4a (fun P => P.exists_tests) (QL.Poly.const 0).fp
    c hc k hk (Rev4.advA_ppt_const k)

end A5Lat4ACor14a

#print axioms A5Lat4ACor14a.closure_A_cor_1_4a
