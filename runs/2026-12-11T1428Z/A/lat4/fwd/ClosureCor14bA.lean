import Fwd4.Cor14bA
import Fwd4.StrFPb
import Rev4.RevFinal
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP
import QL.Papers.P04

/-!
# A5 (`lattices`) paper 4, reader A: Corollary 1.4 (b) from Anthropic's kernel-checked `corollary_1_4b`
(run 2026-12-11T1428Z)

As `ClosureCor14aA.lean`, with `k = largestExponent c₀`: the adversary link is run 1228Z's `Rev4.advA_ppt` with this
run's `Fwd4.strFP_largest` and `Fwd4.strCoinsFP_largest`. Only this theorem's type has to be trusted: it is reader A's
blind reading `ReaderLat4A.reading_cor_1_4b`. Built by the replay, which builds Anthropic's `QL.Papers.P04`.
-/

namespace A5Lat4ACor14b

theorem closure_A_cor_1_4b : type_of% @ReaderLat4A.reading_cor_1_4b :=
  fun c hc c₀ hc₀ => Fwd4.cor14b_A QL.P04.corollary_1_4b (fun P => P.exists_tests) (QL.Poly.const 0).fp
    c hc c₀ hc₀ (Rev4.advA_ppt _ (Fwd4.strFP_largest c₀) (Fwd4.strCoinsFP_largest c₀))

end A5Lat4ACor14b

#print axioms A5Lat4ACor14b.closure_A_cor_1_4b
