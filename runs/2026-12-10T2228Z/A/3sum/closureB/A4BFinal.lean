import Challenge.EndStatement
import Closure.A4BGlueDec
import Closure.A4BGlueOut

/-!
# A4 (3sum-apsp), reader B: four readings from Anthropic's frozen claims (run 2026-12-10T2228Z)

Anthropic's program for each κ is compiled into reader B's memory-only word RAM (`A4BProg.prog`: the n = 0 test, a
bootstrap that frees scratch cells, the word size computed at run time, Anthropic's memory relocated to cells
2^W + u, 17-instruction masked blocks, sign-extending exits); `A4BCore.core` simulates, `A4BFrame.solve` adds
setup and exits, `A4BGlueDec` / `A4BGlueOut` match layouts, answers and time. Reader B's Corollary 39 is not closed
here (its input holds only the blocks p < q; Anthropic's holds all k²).
-/

namespace A4BFinal

theorem closure_B_thm19 : type_of% @ReaderB3S.reading_thm19 :=
  A4B.B_thm19_of ThreeSumApsp.endStatement_theorem_19

theorem closure_B_thm22_3sum : type_of% @ReaderB3S.reading_thm22_3sum :=
  A4B.B_thm22_3sum_of ThreeSumApsp.endStatement_theorem_22_3SUM

theorem closure_B_thm22_minplus : type_of% @ReaderB3S.reading_thm22_minplus :=
  A4B.B_thm22_minplus_of ThreeSumApsp.endStatement_theorem_22_MinPlus

theorem closure_B_thm22_apsp : type_of% @ReaderB3S.reading_thm22_apsp :=
  A4B.B_thm22_apsp_of ThreeSumApsp.endStatement_theorem_22_APSP

end A4BFinal

#print axioms A4BFinal.closure_B_thm19
#print axioms A4BFinal.closure_B_thm22_3sum
#print axioms A4BFinal.closure_B_thm22_minplus
#print axioms A4BFinal.closure_B_thm22_apsp
