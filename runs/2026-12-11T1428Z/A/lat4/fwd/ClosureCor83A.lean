import Fwd4.Cor83
import Fwd4.Ptc
import QL.Consistency.Turing.Papers

/-!
# A5 (`lattices`) paper 4, reader A: Corollary 8.3 from Anthropic's kernel-checked `moduli_turing`
(run 2026-12-11T1428Z)

`Fwd4.cor83_A` proves blind reader A's `ReaderLat4A.reading_cor_8_3` from the type of Anthropic's
`QL.P04.End.moduli_turing` (Corollary 8.3 on probabilistic oracle Turing machines, `Fwd4ModuliTuring`; this module
checks the copy) and from reader A's "computed in polynomial time" turned into Anthropic's `FP unary`
(`Fwd4.fp_nat_of_ptc`, `Fwd4.fp_rat_of_ptc`). Only this theorem's type has to be trusted: it is reader A's blind
reading. Built by the replay, which builds Anthropic's `QL.Consistency.Turing.Papers`.
-/

namespace A5Lat4ACor83

theorem closure_A_cor_8_3 : type_of% @ReaderLat4A.reading_cor_8_3 :=
  fun c c' hc hc' c₀ hc₀ => Fwd4.cor83_A (@QL.P04.End.moduli_turing) Fwd4.fp_nat_of_ptc Fwd4.fp_rat_of_ptc
    c c' hc hc' c₀ hc₀

end A5Lat4ACor83

#print axioms A5Lat4ACor83.closure_A_cor_8_3
