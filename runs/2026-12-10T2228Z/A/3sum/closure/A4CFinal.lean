import Challenge.EndStatement
import Closure.A4CGlueDec
import Closure.A4CGlueOut

/-!
# A4 (3sum-apsp), reader C: the five readings from Anthropic's frozen claims (run 2026-12-10T2228Z)

Each reading of reader C is derived from the frozen theorem of the same claim: Anthropic's program for each `κ`
is compiled into reader C's word RAM at the same word size (`A4CProg.prog`, one 10-instruction block per
instruction; `A4CCore.core` simulates, `A4CFrame.solve` adds setup and exits), and the problem layouts,
answers and time bounds are matched in `A4CGlueDec` / `A4CGlueOut`.
-/

namespace A4CFinal

theorem closure_C_thm19 : type_of% @Reader3SC.reading_thm19 :=
  A4C.C_thm19_of ThreeSumApsp.endStatement_theorem_19

theorem closure_C_thm22_3sum : type_of% @Reader3SC.reading_thm22_3sum :=
  A4C.C_thm22_3sum_of ThreeSumApsp.endStatement_theorem_22_3SUM

theorem closure_C_thm22_minplus : type_of% @Reader3SC.reading_thm22_minplus :=
  A4C.C_thm22_minplus_of ThreeSumApsp.endStatement_theorem_22_MinPlus

theorem closure_C_thm22_apsp : type_of% @Reader3SC.reading_thm22_apsp :=
  A4C.C_thm22_apsp_of ThreeSumApsp.endStatement_theorem_22_APSP

theorem closure_C_cor39_zero : type_of% @Reader3SC.reading_cor39_zero :=
  A4C.C_cor39_zero_of ThreeSumApsp.endStatement_corollary_39_zeroWeight

end A4CFinal

#print axioms A4CFinal.closure_C_thm19
#print axioms A4CFinal.closure_C_thm22_3sum
#print axioms A4CFinal.closure_C_thm22_minplus
#print axioms A4CFinal.closure_C_thm22_apsp
#print axioms A4CFinal.closure_C_cor39_zero
