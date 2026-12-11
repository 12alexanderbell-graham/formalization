import B4.Cor14bB
import B4.RevB
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP
import QL.Papers.P04

/-!
# A5 (`lattices`) paper 4, reader B: Corollary 1.4 (b) from Anthropic's kernel-checked `corollary_1_4b`
(run 2026-12-11T1828Z)

As `ClosureCor14aB.lean`, with `k = largestExponent c₀`: the adversary link is this run's `B4.advB_ppt_largest`
(`B4.advB_ppt` with the writers' `strFPB_largest`, `strCoinsFPB_largest`). Only this theorem's type has to be trusted:
it is reader B's blind reading `ReaderLat4B.reading_cor_1_4b`. Built by the replay, which builds Anthropic's
`QL.Papers.P04`.
-/

namespace A5Lat4BCor14b

theorem closure_B_cor_1_4b : type_of% @ReaderLat4B.reading_cor_1_4b :=
  fun c hc c₀ hc₀ => B4.cor14b_B QL.P04.corollary_1_4b (fun P => P.exists_tests) (QL.Poly.const 0).fp
    c hc c₀ hc₀ (B4.advB_ppt_largest c₀)

end A5Lat4BCor14b

#print axioms A5Lat4BCor14b.closure_B_cor_1_4b
