import Mathlib
import Readings.CurveB
import Closure.CurveLocal
import Closure.CurveCover
import Closure.CurveGen

/-!
# A path on a zero set with Jacobian rank `N - 1` is constant or runs through accumulation points only
(run 2026-12-16T1627Z)

Reader C's curves (zero sets in ℂᴺ with Jacobian rank `N - 1` at every point) may have isolated points
(`x² = 0` in ℂ¹). Along a path the set of parameters where the point is an accumulation point of the zero set is
open (near such a point the zero set is a holomorphic graph over one coordinate, `exists_local_graph`), and so is
its complement (near an isolated point the path cannot move); `[0,1]` is connected.
-/

namespace TargetO.CurveDichotomy

theorem path_dichotomy {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hrank : ∀ z ∈ ReaderCurveB.zeroSet f, (ReaderCurveB.jacobian f z).rank = N - 1)
    (γ : ℝ → Fin N → ℂ) (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hγm : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ ReaderCurveB.zeroSet f) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, AccPt (γ s) (Filter.principal (ReaderCurveB.zeroSet f))) ∨
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = γ 0) := by
  sorry

end TargetO.CurveDichotomy
