import Mathlib

namespace ReaderB

open scoped ContDiff

/-- The plane `ℝ²` with Euclidean structure (coordinates `x 0, x 1`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The open square `(-1,1)²`. -/
def Square : Set Plane := {x | ∀ i, |x i| < 1}

/-- A smooth positive definite Riemannian metric on `(-1,1)²`, given by its coefficient functions
`g i j` (symmetric, `C^∞` on the square, positive definite at every point). -/
def IsSmoothPosDefMetric (g : Fin 2 → Fin 2 → Plane → ℝ) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (g i j) Square) ∧
  (∀ i j, ∀ x ∈ Square, g i j x = g j i x) ∧
  (∀ x ∈ Square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, g i j x * v i * v j)

/-- Coordinate vector `e_i` of the plane. -/
noncomputable def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- `F : U → ℝ³` is a `C^∞` isometric immersion of `(U, g)`: `F` is `C^∞` on the open set `U`,
`⟨∂_i F, ∂_j F⟩ = g_ij` on `U`, and `dF` is injective at each point. -/
def IsIsometricImmersion (g : Fin 2 → Fin 2 → Plane → ℝ) (U : Set Plane) (F : Plane → Space3) :
    Prop :=
  ContDiffOn ℝ ∞ F U ∧
  (∀ x ∈ U, ∀ i j, inner ℝ (fderiv ℝ F x (e i)) (fderiv ℝ F x (e j)) = g i j x) ∧
  (∀ x ∈ U, Function.Injective (fderiv ℝ F x))

/-- A smooth isometric embedding: an isometric immersion that is a topological embedding of `U`. -/
def IsIsometricEmbedding (g : Fin 2 → Fin 2 → Plane → ℝ) (U : Set Plane) (F : Plane → Space3) :
    Prop :=
  IsIsometricImmersion g U F ∧ Topology.IsEmbedding (fun x : U => F x)

/-- Theorem A, both sentences. -/
theorem readingTheoremA :
    ∃ g : Fin 2 → Fin 2 → Plane → ℝ, IsSmoothPosDefMetric g ∧
      (∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → U ⊆ Square →
        ¬ ∃ F : Plane → Space3, IsIsometricImmersion g U F) ∧
      (∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → U ⊆ Square →
        ¬ ∃ F : Plane → Space3, IsIsometricEmbedding g U F) := sorry

/-!
Ambiguities and choices.

* The metric is a 2x2 array of real functions `g i j` on the plane, only meaningful on the square; no
  matrix norm is needed. Smoothness is `ContDiffOn ℝ ∞` on the open square (`∞` is `C^∞`, not analytic).
  Symmetry and positive definiteness are required on the square; positive definiteness is
  `0 < ∑ g_ij v_i v_j` for all nonzero `v : Fin 2 → ℝ`.
* "Open neighborhood U of the origin" for a metric living on the square: `U` is open, contains `0`
  and is contained in the square (the metric is not defined elsewhere).
* A map `F : U → ℝ³` is written as a total function `Plane → Space3` that is `C^∞` on `U`; values outside
  `U` are irrelevant. `fderiv` is used only on the open set `U` where `F` is differentiable, so no
  junk 0 derivative is used. The partial derivatives are `fderiv ℝ F x (e i)`.
* Isometric: `inner ℝ (∂_i F) (∂_j F) = g_ij` on all of `U`. The text notes rank 2 follows; the
  injectivity of `dF` is nevertheless included explicitly so the definition says "immersion" literally
  (it is implied, so it makes the nonexistence claim no weaker).
* Embedding: immersion plus `Topology.IsEmbedding` of the restriction `F|_U` (topological embedding).
  The second sentence of Theorem A is stated as a separate conjunct (it is a consequence of the first).
* The Taylor-jet remark (Cor. flat-jet) is not part of Theorem A and is not formalized.
-/

end ReaderB
