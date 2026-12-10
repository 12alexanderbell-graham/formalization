import OAI.Yamabe.ExoticSphere
import Closure.SmoothPoincare

/-! # Target O, family 381 (O161): reader A's third reading in its intended form, outright (run 2026-12-10T1428Z).
Reader A's `reading_other_structure` is false as written (`A_reading_other_structure_false`, run 2026-12-10T1228Z:
the atlas bound by `∃ c` is captured as a local instance, so the "standard" sphere also carries `c`). Its intended
form names Mathlib's stereographic atlas on the target. `Closure.SmoothPoincare` proves it from the hypothesis
`ExoticFourSphereExists`; here that hypothesis is discharged by the solution's `exotic_four_sphere_exists`, so the
intended reading holds with standard axioms, like the other eight. -/

namespace TargetO.SmoothPoincareSolIntended

open scoped Manifold ContDiff in
open TargetO.SmoothPoincare in
theorem A_other_intended :
    ∃ c : ChartedSpace ReaderSPA.E4 ReaderSPA.S4,
      IsManifold (𝓡 4) ∞ (ReaderSPA.S4With c) ∧
      IsEmpty (@Diffeomorph ℝ _ ReaderSPA.E4 _ _ ReaderSPA.E4 _ _ ReaderSPA.E4 _ ReaderSPA.E4 _
        (𝓡 4) (𝓡 4) (ReaderSPA.S4With c) _ _ ReaderSPA.S4 _ A_stdCharts ∞) :=
  TargetO.SmoothPoincare.A_reading_other_structure_intended OAI.Yamabe.exotic_four_sphere_exists

end TargetO.SmoothPoincareSolIntended

#print axioms TargetO.SmoothPoincareSolIntended.A_other_intended
