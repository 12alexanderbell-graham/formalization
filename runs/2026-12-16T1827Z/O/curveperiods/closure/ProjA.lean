import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveSubspaceA
import Closure.CurveLocalA
import Closure.CurveHeightA

/-!
# Reader A's claim 5 (projective subspace) from the frozen statement (run 2026-12-16T1827Z, row O175)

Reader A: `runs/2026-12-16T1227Z/O/curveperiods/A/reading.lean`, `reading_subspace_projective`.
Frozen: `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`.
Ingredients: `TargetO.CurveSubspaceA.F_le` (reader A's `F` ≤ `curvePeriodField`), `Closure.CurveLocalA`
(an inducing embedding is a frozen `τ`: prime, norm `finiteAbs`, degree `localDegree`), `Closure.CurveHeightA`
(heights; reader A's `≤` against the frozen `<`: apply the frozen statement with `ε / 2` and add the finitely
many proper subspaces that hold the points of height one).
-/

namespace TargetO.CurveProjA

open NumberField IsDedekindDomain

theorem proj_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace) :
    type_of% @ReaderCurveA.reading_subspace_projective := by
  sorry

end TargetO.CurveProjA

#print axioms TargetO.CurveProjA.proj_closes_A
