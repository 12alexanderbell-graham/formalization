import Mathlib

/-!
# Reader C, O143: a three-manifold without conjugate points and without nonpositive curvature

Modelling: the manifold is a `IsManifold I3 ∞ M` with `I3 = 𝓘(ℝ, ℝ³)` and
`ℝ³ = EuclideanSpace ℝ (Fin 3)`. Smooth orientability is expressed with the
maximal atlas. A smooth Riemannian metric is a field of inner products on the
Mathlib tangent spaces, whose chart coefficients are `C^∞`. Sectional curvature
is defined through the Riemann tensor in charts (a tensor, so the condition
`≤ 0` quantified over all charts is chart-independent). Geodesics, Jacobi fields,
conjugate points and focal points are not built here: they are abstract predicates
given as parameters (see the comment block below).
-/

open scoped ContDiff
open Manifold Topology
open Set

namespace ReaderC

/-- The model space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The model with corners `𝓘(ℝ, ℝ³)`. -/
noncomputable abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

/-- Smooth orientability: a family `A` of charts of the maximal `C^∞` atlas covering `M`,
whose transition maps have positive Jacobian determinant on their overlaps. -/
def IsOrientableSmooth (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M E3),
    A ⊆ IsManifold.maximalAtlas I3 ∞ M ∧
    (⋃ e ∈ A, e.source) = univ ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.target ∩ e.symm ⁻¹' e'.source,
      0 < LinearMap.det
        (fderivWithin ℝ (fun z => e' (e.symm z)) e.target y).toLinearMap

/-- A candidate metric: an inner product on each tangent space `TangentSpace I3 x = ℝ³`. -/
abbrev Met (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] :=
  (x : M) → TangentSpace I3 x →L[ℝ] TangentSpace I3 x →L[ℝ] ℝ

/-- Coefficient `g_ij(y)` of a metric in the chart `e` at `y`:
`g(∂_i, ∂_j)` at `e.symm y`, with `∂_i = mfderiv e.symm y (e_i)`. -/
noncomputable def coeff {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (i j : Fin 3) : ℝ :=
  g (e.symm y)
    (mfderiv 𝓘(ℝ, E3) I3 e.symm y (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, E3) I3 e.symm y (EuclideanSpace.single j 1))

/-- Smooth Riemannian metric: symmetric, positive definite on each tangent space, and
with `C^∞` coefficients in every chart of the maximal atlas. -/
def IsSmoothRiemannian {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) : Prop :=
  (∀ (x : M) (v w : TangentSpace I3 x), g x v w = g x w v) ∧
  (∀ (x : M) (v : TangentSpace I3 x), v ≠ 0 → 0 < g x v v) ∧
  (∀ e ∈ IsManifold.maximalAtlas I3 ∞ M, ∀ i j : Fin 3,
    ContDiffOn ℝ ∞ (fun y => coeff g e y i j) e.target)

/-- The coefficient matrix `(g_ij(y))` in a chart. -/
noncomputable def gMat {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => coeff g e y i j

/-- `∂_i g_jl` in the chart. -/
noncomputable def dG {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (i j l : Fin 3) : ℝ :=
  fderiv ℝ (fun z => coeff g e z j l) y (EuclideanSpace.single i 1)

/-- Christoffel symbols `Γ^k_{ij} = ½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})` in a chart. -/
noncomputable def christ {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (k i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (gMat g e y)⁻¹ k l *
    (dG g e y i j l + dG g e y j i l - dG g e y l i j)

/-- Riemann tensor `R^l_{kij} = R(∂_i, ∂_j)∂_k` in a chart, with
`R^l_{kij} = ∂_i Γ^l_{jk} − ∂_j Γ^l_{ik} + Γ^l_{im} Γ^m_{jk} − Γ^l_{jm} Γ^m_{ik}`. -/
noncomputable def riemUp {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (l k i j : Fin 3) : ℝ :=
  fderiv ℝ (fun z => christ g e z l j k) y (EuclideanSpace.single i 1)
  - fderiv ℝ (fun z => christ g e z l i k) y (EuclideanSpace.single j 1)
  + ∑ m, christ g e y l i m * christ g e y m j k
  - ∑ m, christ g e y l j m * christ g e y m i k

/-- Lowered Riemann tensor `R_{pkij} = Σ_l g_{pl} R^l_{kij}`. -/
noncomputable def riemLow {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (p k i j : Fin 3) : ℝ :=
  ∑ l, gMat g e y p l * riemUp g e y l k i j

/-- The bilinear form `g(X, Y)` in chart coordinates at `y`. -/
noncomputable def gBil {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (g : Met M) (e : OpenPartialHomeomorph M E3) (y : E3) (X Y : E3) : ℝ :=
  ∑ i, ∑ j, X i * gMat g e y i j * Y j

/-- Sectional curvature condition `K ≤ 0`: for every chart `e` and point `y`, and
every pair `X, Y` spanning a plane (Gram determinant `> 0`), the numerator
`⟨R(X,Y)Y, X⟩` is at most zero. The Gram determinant is the denominator
`|X|²|Y|² − ⟨X,Y⟩²` of the sectional curvature. -/
def SecNonpos {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (g : Met M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas I3 ∞ M, ∀ y ∈ e.target, ∀ X Y : E3,
    0 < gBil g e y X X * gBil g e y Y Y - gBil g e y X Y ^ 2 →
    ∑ i, ∑ j, ∑ k, ∑ p, X i * Y j * Y k * X p * riemLow g e y p k i j ≤ 0

/-- Theorem thm:main: the existence statement for a closed connected orientable smooth
three-manifold with a smooth metric without conjugate points and no smooth metric of
nonpositive sectional curvature. The notions of "no conjugate points" and
"no focal points" are parameters (see the comment block). -/
theorem reading_thm_main
    (NoConj : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M], Met M → Prop)
    (NoFocal : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M], Met M → Prop) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E3 M)
      (_ : IsManifold I3 ∞ M),
      CompactSpace M ∧ T2Space M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientableSmooth M ∧
      (∃ g : Met M, IsSmoothRiemannian g ∧ NoConj M g) ∧
      (¬ ∃ g : Met M, IsSmoothRiemannian g ∧ SecNonpos g) ∧
      (¬ ∃ g : Met M, IsSmoothRiemannian g ∧ NoFocal M g) := by
  sorry

end ReaderC

/-
Ambiguities and choices (Reader C, O143)

1. Manifold: `IsManifold I3 ∞ M` with `I3 = 𝓘(ℝ, ℝ³)` gives smooth (`C^∞`) charts.
   `CompactSpace`, `ConnectedSpace` and `BoundarylessManifold I3 M` are the Mathlib
   classes for closed (compact, boundaryless) and connected. "Closed" is compact
   plus boundaryless, as the source uses. Hausdorffness is not separately listed; it
   is part of the Mathlib manifold structure of `ChartedSpace`/`IsManifold` only
   through the topology. The source's "closed" is compact and boundaryless; a
   manifold is Hausdorff, and `T2Space M` is stated as a conjunct so the reading
   matches the usual meaning of "closed manifold".

2. Orientable: `IsOrientableSmooth` says there is a family `A` of charts in the
   maximal `C^∞` atlas covering `M`, with positive Jacobian determinant on all
   overlaps (determinant of `fderivWithin` of the transition map on the chart
   target). This is the usual atlas definition. The transition maps are smooth
   on their overlaps by the atlas membership, so the determinant is the honest
   derivative (non-differentiable maps would give determinant 0 and fail the test,
   which does not occur here).

3. Metric: `Met M` is a field of bilinear forms on the Mathlib tangent spaces
   `TangentSpace I3 x` (which are definitionally `ℝ³`). `IsSmoothRiemannian`
   requires symmetry, positivity for nonzero tangent vectors, and that every
   chart coefficient `g(∂_i, ∂_j)` be `C^∞` on the chart target for every chart in
   the maximal atlas. The chart coefficient uses `mfderiv` of the inverse chart,
   so it is the coefficient in the chart's coordinate frame. This is
   chart-independent: changing charts within the maximal atlas transforms the
   coefficients by smooth Jacobian matrices, so "smooth in every chart" is
   the same as "smooth in one atlas".

4. Christoffel symbols and Riemann tensor: defined in each chart from the
   coefficients by the standard formulas (`christ`, `riemUp`). These are chart-
   dependent but the Riemann tensor is a tensor, so the chart-coefficient `riemLow`
   transforms as a tensor, and `SecNonpos` quantifies over all charts of the maximal
   atlas, making the condition chart-independent. The formula is the usual
   `R(∂_i, ∂_j)∂_k = R^l_{kij} ∂_l` with `R^l_{kij} = ∂_i Γ^l_{jk} − ∂_j Γ^l_{ik}
   + Γ^l_{im}Γ^m_{jk} − Γ^l_{jm}Γ^m_{ik}`.

5. Sectional curvature: `K(X, Y) = ⟨R(X,Y)Y, X⟩ / (|X|²|Y|² − ⟨X,Y⟩²)`. `SecNonpos`
   says the numerator is `≤ 0` whenever the denominator is `> 0`. A denominator
   `≤ 0` only arises for dependent `X, Y` (Cauchy–Schwarz for a positive-definite
   form), where the sectional curvature is undefined and no condition is imposed.
   The `∑ i, ∑ j, ∑ k, ∑ p` expression is `Σ X^i Y^j Y^k X^p R_{pkij}`.

6. Geodesics, Jacobi fields, conjugate points, focal points: NOT BUILT. Mathlib
   has no Levi-Civita connection or Jacobi equation. The definitions in this file
   are chart-local. A global notion of geodesic (curves satisfying the
   geodesic equation in every chart), of Jacobi field along such a curve, and of
   conjugate points (a nontrivial Jacobi field vanishing at two times) needs
   transport of fields along curves through charts. None of this is written.
   Therefore `NoConj` and `NoFocal` are abstract predicates on metrics on each
   `M`, given as parameters. The theorem is faithful only when they are read as the
   intended notions. The focal-point sentence of the excerpt
   ("no focal points: `d/ds |J|² > 0` for nonzero normal Jacobi fields with
   `J(0) = 0`") is therefore a parameter too.

7. Obstruction sentences NOT STATED: the abstract-level statements that π₁(M) has
   no proper cocompact isometric action on a nonempty proper CAT(0) space (Theorem
   `thm:no-cat0-action`), and that M has no locally CAT(0) length metric inducing
   its topology (`cor:no-local-cat0`). Mathlib has no CAT(0) spaces, so these
   need a definition of CAT(0) through geodesic triangles, plus isometric actions
   of `FundamentalGroup`, neither of which is in this file. The excerpt does not
   include those proofs; the statements are only described in the introduction.

8. Abstract sentence: "a closed connected orientable smooth three-manifold that
   admits a smooth Riemannian metric without conjugate points but admits no smooth
   Riemannian metric of nonpositive sectional curvature" is the existence
   conjunction of `reading_thm_main`.

9. Existence is over `M : Type`, with the instances bundled in the `∃`. A single
   specific manifold is not named in the excerpt (the construction is in later
   sections), so the reading asserts existence of some `M` with the properties.

10. The `∞` in `IsManifold.maximalAtlas I3 ∞ M` and `ContDiffOn ℝ ∞` is `C^∞` (from
    `open scoped ContDiff`), not analytic.
-/
