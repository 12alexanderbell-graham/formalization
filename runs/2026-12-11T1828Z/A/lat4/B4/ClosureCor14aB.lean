import B4.Cor14aB
import B4.RevB
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP
import QL.Papers.P04

/-!
# A5 (`lattices`) paper 4, reader B: Corollary 1.4 (a) from Anthropic's kernel-checked `corollary_1_4a`
(run 2026-12-11T1828Z)

`B4.cor14a_B` proves blind reader B's `ReaderLat4B.reading_cor_1_4a` from the frozen `QL.P04.Corollary_1_4a` and
three facts that are Anthropic's or ours: Anthropic's `QL.Common.PolyOracleProgram.exists_tests` (whose type
`QL.Fwd4ExistsTests` copies; this module checks the copy), `FP` of the constant `0` (`(QL.Poly.const 0).fp`, as in
Anthropic's `moduli_turing`), and this run's `B4.advB_ppt_const`. Only this theorem's type has to be trusted: it is
reader B's blind reading. Built by the replay, which builds Anthropic's `QL.Papers.P04`.
-/

namespace A5Lat4BCor14a

theorem closure_B_cor_1_4a : type_of% @ReaderLat4B.reading_cor_1_4a :=
  fun c hc k hk => B4.cor14a_B QL.P04.corollary_1_4a (fun P => P.exists_tests) (QL.Poly.const 0).fp
    c hc k hk (B4.advB_ppt_const k)

end A5Lat4BCor14a

#print axioms A5Lat4BCor14a.closure_B_cor_1_4a
