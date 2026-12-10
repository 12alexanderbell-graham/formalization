import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
open scoped Manifold ContDiff
#check @Diffeomorph.contMDiff_toFun
#check @Diffeomorph.contMDiff_invFun
-- a Diffeomorph is exactly an equiv, ContMDiff both ways
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
  (e : X ≃ Y) (h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ e) (h2 : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm) :
  X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y := ⟨e, h1, h2⟩
#print axioms EuclideanSpace.instIsManifoldSphere
