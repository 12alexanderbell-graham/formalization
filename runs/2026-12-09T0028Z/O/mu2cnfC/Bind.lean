import Closure.MU2GlueC
import Closure.MU2CConv

/-!
# O155: reader C's `reading_minuncut_2cnf` CLOSED (binding form, against OpenAI's frozen `MinUncut.main`; run 2026-12-09T0028Z)

Run 2026-12-05T0228Z's glue `MU2C.closure_C_minuncut_2cnf` (decider from the frozen Min-UnCut reduction, `cnfC`,
`OPTdel_le`, `optUncut_le_card`, Cook–Levin in reader C's model) with its one open link, the converter, now built
(`MU2CC.convComp2`), applied to OpenAI's `OAI.MinUncut.main` (this line's target).
-/

namespace MU2CBind

/-- The converter interface of the glue, filled. -/
noncomputable def conv2C : MU2C.Conv2C := ⟨MU2CC.convComp2, MU2CC.convComp2_fin⟩

/-- **Closed.** Reader C's cor:min-2cnf-deletion: for every real `C > 1`, a polynomial-time `C`-approximation for
minimum 2CNF clause deletion (distinct indices counted) implies `P = NP`. -/
theorem closure_C_reading_minuncut_2cnf : type_of% @ReaderC.reading_minuncut_2cnf :=
  MU2C.closure_C_minuncut_2cnf OAI.MinUncut.main conv2C

end MU2CBind

#print axioms MU2CBind.closure_C_reading_minuncut_2cnf
