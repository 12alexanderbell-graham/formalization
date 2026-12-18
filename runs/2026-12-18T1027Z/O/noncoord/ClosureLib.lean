import Mathlib
import Readings.Noncoord
import OAI.AlgebraicGeometry.AbhyankarSathaye.Counterexample

/-! # Target O, family O10: Theorem 1.1 for the named F closed from OpenAI's library (run 2026-12-18T1027Z)

Row O10 recorded "R/(F) ≅ ℂ^[3] for the named F unstated" (no comparator challenge states it; the frozen
`AbhyankarSathaye` challenge states only `∃ F`). A library search of the O-noncoord build (`lib_probe.sh`, the
solution module's import closure) found `OAI.AbhyankarSathaye.counterexample`, proved, in the module the frozen
`exists_noncoordinate_polynomial` is proved from: for the library's `F` (the manuscript's F term by term),
`R ⧸ (F) ≃ₐ[ℂ] ℂ[3]` (the explicit `fiberEquiv`), every partial derivative of F vanishes at `criticalPoint`
= (2, 0, -1/2, 1/2), F(criticalPoint) = -1, and F is not a coordinate. This module closes every reader's
`reading_thm_quotient` and `reading_thm_gradient` from it (each reader's F equals the library's by `ring`; each
reader's point equals `criticalPoint` by evaluation). This imports the library module, not the comparator
challenge (same declaration names). The noncoordinate readings were closed earlier against `CommutingDerivations`
(run 2026-11-27T1248Z) and the corollary against `AbhyankarSathaye` (run 2026-11-27T0628Z). -/

namespace TargetO.NoncoordLib

open MvPolynomial

theorem F_A : ReaderA.ReadingO10A.F = OAI.AbhyankarSathaye.F := by
  simp only [ReaderA.ReadingO10A.F, ReaderA.ReadingO10A.p, ReaderA.ReadingO10A.x,
    ReaderA.ReadingO10A.y, ReaderA.ReadingO10A.s, ReaderA.ReadingO10A.h, ReaderA.ReadingO10A.u,
    ReaderA.ReadingO10A.v, ReaderA.ReadingO10A.w, OAI.AbhyankarSathaye.F, OAI.AbhyankarSathaye.p,
    OAI.AbhyankarSathaye.P, OAI.AbhyankarSathaye.x, OAI.AbhyankarSathaye.y, OAI.AbhyankarSathaye.s,
    OAI.AbhyankarSathaye.S, OAI.AbhyankarSathaye.h, OAI.AbhyankarSathaye.u, OAI.AbhyankarSathaye.v,
    OAI.AbhyankarSathaye.w] <;> ring

theorem F_B : ReaderB.ReadingB.F = OAI.AbhyankarSathaye.F := by
  simp only [ReaderB.ReadingB.F, ReaderB.ReadingB.p, ReaderB.ReadingB.x,
    ReaderB.ReadingB.y, ReaderB.ReadingB.s, ReaderB.ReadingB.h, ReaderB.ReadingB.u,
    ReaderB.ReadingB.v, ReaderB.ReadingB.w, OAI.AbhyankarSathaye.F, OAI.AbhyankarSathaye.p,
    OAI.AbhyankarSathaye.P, OAI.AbhyankarSathaye.x, OAI.AbhyankarSathaye.y, OAI.AbhyankarSathaye.s,
    OAI.AbhyankarSathaye.S, OAI.AbhyankarSathaye.h, OAI.AbhyankarSathaye.u, OAI.AbhyankarSathaye.v,
    OAI.AbhyankarSathaye.w] <;> ring

theorem F_C : ReaderC.O10Reading.FF = OAI.AbhyankarSathaye.F := by
  simp only [ReaderC.O10Reading.FF, ReaderC.O10Reading.pP, ReaderC.O10Reading.xX,
    ReaderC.O10Reading.yY, ReaderC.O10Reading.sS, OAI.AbhyankarSathaye.F, OAI.AbhyankarSathaye.p,
    OAI.AbhyankarSathaye.P, OAI.AbhyankarSathaye.x, OAI.AbhyankarSathaye.y, OAI.AbhyankarSathaye.s,
    OAI.AbhyankarSathaye.S, OAI.AbhyankarSathaye.h, OAI.AbhyankarSathaye.u, OAI.AbhyankarSathaye.v,
    OAI.AbhyankarSathaye.w] <;> ring

/-- The readers' point (2, 0, -1/2, 1/2) is the library's `criticalPoint`. -/
theorem point_eq : (![2, 0, -1/2, 1/2] : Fin 4 → ℂ) = OAI.AbhyankarSathaye.criticalPoint := by
  funext i
  fin_cases i <;> simp [OAI.AbhyankarSathaye.criticalPoint]

theorem A_quotient : type_of% @ReaderA.ReadingO10A.reading_thm_quotient := by
  rw [F_A]; exact OAI.AbhyankarSathaye.counterexample.1

theorem B_quotient : type_of% @ReaderB.ReadingB.reading_thm_quotient := by
  rw [F_B]; exact OAI.AbhyankarSathaye.counterexample.1

theorem C_quotient : type_of% @ReaderC.O10Reading.reading_thm_quotient := by
  rw [F_C]; exact OAI.AbhyankarSathaye.counterexample.1

theorem A_gradient : type_of% @ReaderA.ReadingO10A.reading_thm_gradient := by
  intro i
  have hP : ReaderA.ReadingO10A.P = OAI.AbhyankarSathaye.criticalPoint := point_eq
  rw [hP, F_A]; exact OAI.AbhyankarSathaye.counterexample.2.1 i

theorem B_gradient : type_of% @ReaderB.ReadingB.reading_thm_gradient := by
  intro i
  rw [point_eq, F_B]; exact OAI.AbhyankarSathaye.counterexample.2.1 i

theorem C_gradient : type_of% @ReaderC.O10Reading.reading_thm_gradient := by
  intro i
  rw [point_eq, F_C]; exact OAI.AbhyankarSathaye.counterexample.2.1 i

end TargetO.NoncoordLib

#print axioms TargetO.NoncoordLib.A_quotient
#print axioms TargetO.NoncoordLib.B_quotient
#print axioms TargetO.NoncoordLib.C_quotient
#print axioms TargetO.NoncoordLib.A_gradient
#print axioms TargetO.NoncoordLib.B_gradient
#print axioms TargetO.NoncoordLib.C_gradient
