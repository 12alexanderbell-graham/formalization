import Mathlib
import Closure.BSDClosureWeak
import Closure.BSDWeakMW
import OAI.NumberTheory.BSD.RADCOM
/-!
# O176, BSD: the three readers' weak claims closed outright; reader C's rank claim reduced to weak Mordell–Weil
(run 2026-12-20T1427Z)

Run 2026-12-20T1227Z closed the weak claims ("L(1) = 0 ⇔ E(ℚ) infinite") from `MainStatement` and the named bridge
`TorsionFinite` (`ClosureWeak.lean`), recorded as absent from Mathlib at the pin. It is not absent: Mathlib at the pin
(d13f23b) has `WeierstrassCurve.Affine.finite_torsion` (Stoll, `Mathlib/NumberTheory/Height/EllipticCurve.lean`,
for every field with the Northcott property, ℚ included). This run also proved it independently by an explicit
height argument (`TorsionFinite.lean`, Mathlib only); the closure below uses Mathlib's theorem.
`OAI.NumberTheory.BSD.RADCOM.main` is OpenAI's proved `MainStatement`.

Reader C's rank claim also needs finite generation of `C(ℚ)/tors` (`MordellWeilQuot`); `Closure.BSDWeakMW` derives it
from weak Mordell–Weil (`WeakMWC`, finite index of `2·C(ℚ)`) with Mathlib's descent theorem and height machinery.
-/
namespace BSDClosure

/-- The named bridge of `ClosureWeak.lean`, from Mathlib at the pin. -/
theorem torsionFinite_proved : TorsionFinite := fun E _ =>
  Set.finite_coe_iff.mp (WeierstrassCurve.Affine.finite_torsion (W := E.toAffine))

/-- Reader A, `reading_bsd_weak`. -/
theorem closure_A_weak_main : type_of% @ReaderBSDA.reading_bsd_weak :=
  closure_A_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

/-- Reader B, `reading_bsd_weak`. -/
theorem closure_B_weak_main : type_of% @ReaderBSDB.reading_bsd_weak :=
  closure_B_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

/-- Reader C, `reading_bsd_weak`. -/
theorem closure_C_weak_main : type_of% @ReaderBSDC.reading_bsd_weak :=
  closure_C_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

/-- Reader C, `reading_bsd_rank`, from weak Mordell–Weil alone (the only open link of reader C). -/
theorem closure_C_rank_weakMW (hW : BSDClosureMW.WeakMWC) : type_of% @ReaderBSDC.reading_bsd_rank :=
  closure_C_rank OAI.NumberTheory.BSD.RADCOM.main (BSDClosureMW.mordellWeilQuot_of_weakMW hW)

end BSDClosure
