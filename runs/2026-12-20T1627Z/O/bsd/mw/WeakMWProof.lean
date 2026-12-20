import Mathlib
import Closure.BSDWeakMW
import Closure.BSDKummer
/-!
# O176, BSD: run 1427Z's named bridge `WeakMWC` proved (run 2026-12-20T1627Z)

`BSDClosureMW.WeakMWC` (weak Mordell–Weil on reader C's models `y² = x³ + ax + b`, `a, b ∈ ℤ`) is
`KummerQ.weak_mordell_weil` (`Closure.BSDKummer`, Mathlib only). Reader C's `wmodel a b` and `KummerQ.short a b` have
the same fields, so the statement is used as is.
-/
namespace BSDClosureMW

/-- **`WeakMWC`**, the last named bridge of O176's readings, proved. -/
theorem weakMWC_proved : WeakMWC := fun a b inst => @KummerQ.weak_mordell_weil a b inst

/-- `MordellWeilQuot` (run 1227Z's named bridge), now with no hypothesis. -/
theorem mordellWeilQuot_proved :
    ∀ (a b : ℤ) [(ReaderBSDC.wmodel a b).IsElliptic],
      Module.Finite ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b) ⧸
        Submodule.torsion ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b))) :=
  mordellWeilQuot_of_weakMW weakMWC_proved

end BSDClosureMW
