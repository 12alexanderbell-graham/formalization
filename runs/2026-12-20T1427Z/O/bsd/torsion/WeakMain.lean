import Mathlib
import Closure.BSDClosureWeak
import Closure.BSDTorsionFinite
import OAI.NumberTheory.BSD.RADCOM
/-!
# O176, BSD: the three readers' weak claims ("L(1) = 0 ⇔ E(ℚ) infinite") closed outright (run 2026-12-20T1427Z)

Run 2026-12-20T1227Z closed them from `MainStatement` and the named bridge `TorsionFinite` (`ClosureWeak.lean`).
`TorsionFiniteQ.torsion_finite` (`Closure.BSDTorsionFinite`, Mathlib only, standard axioms) proves the bridge, and
`OAI.NumberTheory.BSD.RADCOM.main` is OpenAI's proved `MainStatement`. Each theorem below is a reader's claim exactly,
with no hypothesis.
-/
namespace BSDClosure

/-- The named bridge of `ClosureWeak.lean`, proved. -/
theorem torsionFinite_proved : TorsionFinite := fun E _ => TorsionFiniteQ.torsion_finite E

/-- Reader A, `reading_bsd_weak`. -/
theorem closure_A_weak_main : type_of% @ReaderBSDA.reading_bsd_weak :=
  closure_A_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

/-- Reader B, `reading_bsd_weak`. -/
theorem closure_B_weak_main : type_of% @ReaderBSDB.reading_bsd_weak :=
  closure_B_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

/-- Reader C, `reading_bsd_weak`. -/
theorem closure_C_weak_main : type_of% @ReaderBSDC.reading_bsd_weak :=
  closure_C_weak OAI.NumberTheory.BSD.RADCOM.main torsionFinite_proved

end BSDClosure
