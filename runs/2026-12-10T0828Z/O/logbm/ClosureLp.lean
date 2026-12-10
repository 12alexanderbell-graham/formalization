import Mathlib
import Readings.logbm
import ComparatorChallenges.LogBrunnMinkowski
import Closure.LogBM
import Closure.LogBMLpLemmas

/-! # Target O, family O47 (logarithmic and `L_p` Brunn–Minkowski): closures of Corollary 1.2 (run 2026-12-10T0828Z).
Frozen statement `OAI.LogBrunnMinkowski.main` (even log-BM, volumes in `ℝ≥0∞`), taken with `type_of%`, never retyped.
Each reader's Corollary 1.2 (symmetric `L_p` Brunn–Minkowski, `0 < p < 1`) follows from `TargetO.LogBMLp.lp_bm`,
which derives it from `main` at the weight `s = tβ/((1-t)α + tβ)` (`α = |K|^{p/n}`, `β = |L|^{p/n}`) and proves the
Wulff body's volume finite (reader A's extra conjunct). The readers' Wulff bodies and support functions agree with
the frozen ones (`wulff_eqA/B/C` of `Closure.LogBM`; support functions by definition). -/

namespace TargetO.LogBMLp

open OAI.LogBrunnMinkowski

theorem closure_A_reading_cor_1_2 (H : type_of% @main) : type_of% @ReaderA.reading_cor_1_2 := by
  intro n hn K L hK hL hKs hLs p hp0 hp1 t ht0 ht1
  have := lp_bm H n hn K L hK hL (TargetO.LogBM.sym_of_neg hKs) (TargetO.LogBM.sym_of_neg hLs) p hp0 t ht0 ht1
  rw [TargetO.LogBM.wulff_eqA]; exact this

theorem closure_B_reading_cor_1_2 (H : type_of% @main) : type_of% @ReaderB.reading_cor_1_2 := by
  intro n hn K L hK hL hKs hLs p hp0 hp1 t ht0 ht1
  have := lp_bm H n hn K L hK hL (TargetO.LogBM.sym_of_neg hKs) (TargetO.LogBM.sym_of_neg hLs) p hp0 t ht0 ht1
  rw [TargetO.LogBM.wulff_eqB]; exact this.2

theorem closure_C_reading_corollary_1_2 (H : type_of% @main) : type_of% @ReaderC.reading_corollary_1_2 := by
  intro n hn K L hK hL hKs hLs p hp0 hp1 t ht0 ht1
  have := lp_bm H n hn K L hK hL hKs hLs p hp0 t ht0 ht1
  rw [TargetO.LogBM.wulff_eqC]; exact this.2

end TargetO.LogBMLp

#print axioms TargetO.LogBMLp.closure_A_reading_cor_1_2
#print axioms TargetO.LogBMLp.closure_B_reading_cor_1_2
#print axioms TargetO.LogBMLp.closure_C_reading_corollary_1_2
