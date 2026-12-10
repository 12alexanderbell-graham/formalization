import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph

open scoped Manifold Topology ContDiff

namespace OAI.Yamabe
abbrev Coord4 := EuclideanSpace ℝ (Fin 4)
abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)


-- the instances on the sphere
example : (inferInstance : ChartedSpace Coord4 Sphere4) = (letI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (4 + 1)); EuclideanSpace.instChartedSpaceSphere) := rfl
example : IsManifold (𝓡 4) ∞ Sphere4 := inferInstance
example : IsManifold (𝓡 4) ω Sphere4 := inferInstance
example : CompactSpace Sphere4 := inferInstance
-- infinity is C^∞ not ω
example : ((∞ : WithTop ℕ∞)) ≠ ω := by decide
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
-- the standard sphere is not "exotic" with respect to itself
example : Nonempty (Sphere4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4) := ⟨Diffeomorph.refl _ _ _⟩
example : ¬ ExoticFourSphere Sphere4 := fun h => h.2.2 ⟨Diffeomorph.refl _ _ _⟩
end OAI.Yamabe
