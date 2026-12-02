import Readings.c1entropy
import Closure.ManifoldPi

/-! # Target O, family O97 (scope document 151): reader B's two manifold readings (`readingMq_isManifold`,
`readingMq_boundaryless`: `Circle × (S²)^{q+1}` with the model `𝓡 1 × Π 𝓡 2` is a smooth boundaryless manifold),
proved from Mathlib and the general bridge `TargetO.ManifoldPi` (run 2026-12-02T0828Z). No frozen statement is
involved: these are facts the frozen statement presupposes (its manifold is embedded in Euclidean space). -/

open scoped Manifold ContDiff

namespace TargetO.C1Entropy

theorem closure_B_isManifold : type_of% @ReaderB.readingMq_isManifold := by
  intro q
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact IsManifold.prod (I := 𝓡 1) Circle (Fin (q + 1) → ReaderB.Sph2)

theorem closure_B_boundaryless : type_of% @ReaderB.readingMq_boundaryless := by
  intro q
  infer_instance

end TargetO.C1Entropy

#print axioms TargetO.C1Entropy.closure_B_isManifold
#print axioms TargetO.C1Entropy.closure_B_boundaryless
