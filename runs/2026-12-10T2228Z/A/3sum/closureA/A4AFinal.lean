import Challenge.EndStatement
import Closure.A4AGlueDec
import Closure.A4AGlueOut

/-!
# A4 (3sum-apsp), reader A: the five readings from Anthropic's frozen claims (run 2026-12-10T2228Z)

Anthropic's program for each κ is compiled into reader A's memory-only word RAM, where `n` sits in cell 0 and the
input from cell 1, so no cell is free at the start (`A4AProg.prog`: n squared in place to an address past every
input and output cell, cells 1–15 saved there, n recovered by counting, the word size computed at run time,
Anthropic's memory relocated to cells 2^W + u, 17-instruction masked blocks, outputs below cell 16 staged and put
back with `const r r; add r r 0; load r r`). `A4ACore.core` simulates, `A4AFrame.solve`/`zero` add setup and
exits, `A4AGlueDec`/`A4AGlueOut` match layouts, answers and time.
-/

namespace A4AFinal

theorem closure_A_thm19 : type_of% @Reader3SA.reading_thm19 :=
  A4A.A_thm19_of ThreeSumApsp.endStatement_theorem_19

theorem closure_A_thm22_3sum : type_of% @Reader3SA.reading_thm22_3sum :=
  A4A.A_thm22_3sum_of ThreeSumApsp.endStatement_theorem_22_3SUM

theorem closure_A_thm22_minplus : type_of% @Reader3SA.reading_thm22_minplus :=
  A4A.A_thm22_minplus_of ThreeSumApsp.endStatement_theorem_22_MinPlus

theorem closure_A_thm22_apsp : type_of% @Reader3SA.reading_thm22_apsp :=
  A4A.A_thm22_apsp_of ThreeSumApsp.endStatement_theorem_22_APSP

theorem closure_A_cor39_zero : type_of% @Reader3SA.reading_cor39_zero :=
  A4A.A_cor39_zero_of ThreeSumApsp.endStatement_corollary_39_zeroWeight

end A4AFinal

#print axioms A4AFinal.closure_A_thm19
#print axioms A4AFinal.closure_A_thm22_3sum
#print axioms A4AFinal.closure_A_thm22_minplus
#print axioms A4AFinal.closure_A_thm22_apsp
#print axioms A4AFinal.closure_A_cor39_zero
