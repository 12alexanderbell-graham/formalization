import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading A of O143: a three-manifold without conjugate points or nonpositive curvature

A closed connected orientable smooth three-manifold is a type with a charted space structure
modelled on `EuclideanSpace ℝ (Fin 3)`, a smooth (`∞`, not analytic) manifold structure
for `𝓡 3`, Hausdorff, compact, connected, boundaryless, and orientable (an oriented sub-atlas of
the maximal smooth atlas). Mathlib has no Levi-Civita connection or curvature: a Riemannian
metric is given by its coordinate matrices in the charts of the atlas with the tensor
transformation law, and Christoffel symbols, the Riemann tensor, geodesics and Jacobi fields
(linearized geodesic equation) are written in charts. CAT(0) spaces are defined through the
Bruhat–Tits (CN) inequality. Ambiguities and choices are listed at the end of the file.
-/

open scoped ContDiff Manifold Topology

namespace ReaderA
namespace ConjPoints

/-- Model space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate basis vector `∂_i`. -/
noncomputable def ebasis (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Transition map `e' ∘ e⁻¹` between two charts. -/
def trans {M : Type} [TopologicalSpace M] (e e' : OpenPartialHomeomorph M E3) : E3 → E3 :=
  fun y => e' (e.symm y)

/-! ## Orientability and closed three-manifolds -/

/-- Orientable: some sub-atlas of the maximal `C^∞` atlas covers `M` and all its transition maps
have positive Jacobian determinant on chart overlaps. -/
def IsOrientable (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M E3),
    A ⊆ (contDiffGroupoid ∞ (𝓡 3)).maximalAtlas M ∧
    (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y : E3, y ∈ e.target → e.symm y ∈ e'.source →
      0 < (fderiv ℝ (trans e e') y).det

/-- Closed (compact, Hausdorff, boundaryless), connected, orientable smooth three-manifold. -/
def IsClosedConnOrient3 (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] : Prop :=
  IsManifold (𝓡 3) ∞ M ∧ T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
    BoundarylessManifold (𝓡 3) M ∧ IsOrientable M

/-! ## Riemannian metrics in charts -/

/-- Coordinate expressions `g_{ij}` of a metric, one matrix-valued function per chart. -/
abbrev MetricCoords (M : Type) [TopologicalSpace M] :=
  OpenPartialHomeomorph M E3 → E3 → Matrix (Fin 3) (Fin 3) ℝ

/-- Bilinear form `A(ξ, ζ) = ∑ A_{ij} ξ^i ζ^j`. -/
def bil (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ ζ : E3) : ℝ := ∑ i, ∑ j, A i j * ξ i * ζ j

section Metric

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

/-- A `C^∞` Riemannian metric: smooth positive definite coordinate matrices on every chart of
the atlas, transforming as a `(0,2)`-tensor under the (smooth) transition maps. -/
structure IsSmoothMetric (G : MetricCoords M) : Prop where
  smooth : ∀ e ∈ atlas E3 M, ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun y => G e y i j) e.target
  posDef : ∀ e ∈ atlas E3 M, ∀ y ∈ e.target, (G e y).PosDef
  compat : ∀ e ∈ atlas E3 M, ∀ e' ∈ atlas E3 M, ∀ y : E3, y ∈ e.target → e.symm y ∈ e'.source →
    ∀ ξ ζ : E3, bil (G e y) ξ ζ =
      bil (G e' (trans e e' y)) (fderiv ℝ (trans e e') y ξ) (fderiv ℝ (trans e e') y ζ)

/-- Partial derivative `∂_l F (y)`. -/
noncomputable def pd (F : E3 → ℝ) (y : E3) (l : Fin 3) : ℝ := fderiv ℝ F y (ebasis l)

/-- Christoffel symbols of the Levi-Civita connection in a chart:
`Γ^k_{ij} = ½ g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel (G : MetricCoords M) (e : OpenPartialHomeomorph M E3) (y : E3)
    (k i j : Fin 3) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ l, (G e y)⁻¹ k l *
    (pd (fun z => G e z j l) y i + pd (fun z => G e z i l) y j - pd (fun z => G e z i j) y l)

/-- Riemann tensor `R(∂_i, ∂_j)∂_k = R^l_{ijk} ∂_l`, with
`R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_{[X,Y]} Z`:
`R^l_{ijk} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^l_{im} Γ^m_{jk} - Γ^l_{jm} Γ^m_{ik}`. -/
noncomputable def riemann (G : MetricCoords M) (e : OpenPartialHomeomorph M E3) (y : E3)
    (l i j k : Fin 3) : ℝ :=
  pd (fun z => christoffel G e z l j k) y i - pd (fun z => christoffel G e z l i k) y j +
    ∑ m, (christoffel G e y l i m * christoffel G e y m j k -
      christoffel G e y l j m * christoffel G e y m i k)

/-- Numerator `⟨R(X,Y)Y, X⟩` of the sectional curvature of the plane spanned by `X, Y`. -/
noncomputable def secNum (G : MetricCoords M) (e : OpenPartialHomeomorph M E3) (y : E3)
    (X Y : E3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ m, ∑ l, riemann G e y m i j k * X i * Y j * Y k * G e y m l * X l

/-- Sectional curvature everywhere at most zero: `K(X,Y) = ⟨R(X,Y)Y,X⟩ / (|X|²|Y|² - ⟨X,Y⟩²)`
has a positive denominator on independent pairs, so `K ≤ 0` iff the numerator is `≤ 0`. -/
def NonposCurv (G : MetricCoords M) : Prop :=
  ∀ e ∈ atlas E3 M, ∀ y ∈ e.target, ∀ X Y : E3, secNum G e y X Y ≤ 0

/-! ## Geodesics and Jacobi fields -/

/-- Coordinate curve `e ∘ γ`. -/
def coordCurve (e : OpenPartialHomeomorph M E3) (γ : ℝ → M) : ℝ → E3 := fun s => e (γ s)

/-- A (complete) geodesic `γ : ℝ → M`: in every chart, `c = e ∘ γ` is `C²` on the open set of
times spent in the chart and solves `c''^k + Γ^k_{ij}(c) c'^i c'^j = 0`. -/
structure IsGeodesic (G : MetricCoords M) (γ : ℝ → M) : Prop where
  cont : Continuous γ
  smooth : ∀ e ∈ atlas E3 M, ContDiffOn ℝ 2 (coordCurve e γ) {t | γ t ∈ e.source}
  eqn : ∀ e ∈ atlas E3 M, ∀ t : ℝ, γ t ∈ e.source → ∀ k : Fin 3,
    deriv (deriv (coordCurve e γ)) t k +
      ∑ i, ∑ j, christoffel G e (coordCurve e γ t) k i j *
        deriv (coordCurve e γ) t i * deriv (coordCurve e γ) t j = 0

/-- A vector field along a curve, given by its coordinate vector in each chart. -/
abbrev FieldAlong (M : Type) [TopologicalSpace M] := OpenPartialHomeomorph M E3 → ℝ → E3

/-- Jacobi field along `γ`: coordinate vectors transform as tangent vectors, are `C²`, and solve
the Jacobi equation, written in a chart as the linearized geodesic equation
`ξ'' + (∂Γ(c)·ξ)(c', c') + 2 Γ(c)(c', ξ') = 0`. -/
structure IsJacobiField (G : MetricCoords M) (γ : ℝ → M) (J : FieldAlong M) : Prop where
  compat : ∀ e ∈ atlas E3 M, ∀ e' ∈ atlas E3 M, ∀ t : ℝ, γ t ∈ e.source → γ t ∈ e'.source →
    J e' t = fderiv ℝ (trans e e') (e (γ t)) (J e t)
  smooth : ∀ e ∈ atlas E3 M, ContDiffOn ℝ 2 (J e) {t | γ t ∈ e.source}
  eqn : ∀ e ∈ atlas E3 M, ∀ t : ℝ, γ t ∈ e.source → ∀ k : Fin 3,
    deriv (deriv (J e)) t k +
      ∑ i, ∑ j, fderiv ℝ (fun z => christoffel G e z k i j) (coordCurve e γ t) (J e t) *
        deriv (coordCurve e γ) t i * deriv (coordCurve e γ) t j +
      2 * ∑ i, ∑ j, christoffel G e (coordCurve e γ t) k i j *
        deriv (coordCurve e γ) t i * deriv (J e) t j = 0

/-- Value of a field along `γ` at time `t`, in the preferred chart at `γ t`. -/
def Jat (J : FieldAlong M) (γ : ℝ → M) (t : ℝ) : E3 := J (chartAt E3 (γ t)) t

/-- Velocity of `γ` at `t` in the preferred chart at `γ t`. -/
noncomputable def velAt (γ : ℝ → M) (t : ℝ) : E3 := deriv (coordCurve (chartAt E3 (γ t)) γ) t

/-- Metric matrix at `γ t` in the preferred chart at `γ t`. -/
def gAt (G : MetricCoords M) (γ : ℝ → M) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  G (chartAt E3 (γ t)) (chartAt E3 (γ t) (γ t))

/-- No conjugate points: no nonzero Jacobi field along a geodesic vanishes at two distinct
times. -/
def NoConjugatePoints (G : MetricCoords M) : Prop :=
  ∀ γ : ℝ → M, IsGeodesic G γ → ∀ J : FieldAlong M, IsJacobiField G γ J →
    ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ → Jat J γ t₁ = 0 → Jat J γ t₂ = 0 → ∀ t : ℝ, Jat J γ t = 0

/-- No focal points: for every nonzero normal Jacobi field `J` along a unit-speed geodesic with
`J(0) = 0`, `d/ds |J(s)|² > 0` for `s > 0`. -/
def NoFocalPoints (G : MetricCoords M) : Prop :=
  ∀ γ : ℝ → M, IsGeodesic G γ → (∀ t, bil (gAt G γ t) (velAt γ t) (velAt γ t) = 1) →
    ∀ J : FieldAlong M, IsJacobiField G γ J →
      (∀ t, bil (gAt G γ t) (Jat J γ t) (velAt γ t) = 0) →
      Jat J γ 0 = 0 → (∃ t, Jat J γ t ≠ 0) →
      ∀ s : ℝ, 0 < s → ∃ D : ℝ, 0 < D ∧
        HasDerivAt (fun r => bil (gAt G γ r) (Jat J γ r) (Jat J γ r)) D s

end Metric

/-! ## CAT(0) geometry -/

/-- `σ` restricted to `[0, d(x,y)]` is a geodesic segment from `x` to `y` for the distance `d`. -/
def IsGeodSeg {α : Type} (d : α → α → ℝ) (σ : ℝ → α) (x y : α) : Prop :=
  σ 0 = x ∧ σ (d x y) = y ∧
    ∀ s ∈ Set.Icc 0 (d x y), ∀ s' ∈ Set.Icc 0 (d x y), d (σ s) (σ s') = |s - s'|

/-- CAT(0) for the subset `S` with the induced distance: `S` is geodesic (segments inside `S`)
and every segment inside `S` satisfies the Bruhat–Tits CN inequality against every point
of `S`. -/
def IsCAT0On {α : Type} (d : α → α → ℝ) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S,
    (∃ σ : ℝ → α, IsGeodSeg d σ y z ∧ ∀ s ∈ Set.Icc 0 (d y z), σ s ∈ S) ∧
    ∀ σ : ℝ → α, IsGeodSeg d σ y z → (∀ s ∈ Set.Icc 0 (d y z), σ s ∈ S) →
      ∀ w ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        d w (σ (t * d y z)) ^ 2 ≤
          (1 - t) * d w y ^ 2 + t * d w z ^ 2 - t * (1 - t) * d y z ^ 2

/-- The group `Γ` admits a proper cocompact isometric action on a nonempty proper CAT(0)
space. -/
def HasProperCocompactCAT0Action (Γ : Type) [Group Γ] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (_ : Nonempty X) (_ : MulAction Γ X),
    IsIsometricSMul Γ X ∧ IsCAT0On (dist : X → X → ℝ) Set.univ ∧
    (∀ K : Set X, IsCompact K → {g : Γ | ∃ k ∈ K, g • k ∈ K}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, g • k = x

section MetricOnM

variable {M : Type} [TopologicalSpace M]

/-- `d` is a metric on `M` inducing its topology. -/
def IsMetricInducingTopology (d : M → M → ℝ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    ∀ U : Set M, IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, d x y < r → y ∈ U

/-- Length metric: `d(x,y)` is the infimum of lengths (suprema of partition sums) of continuous
paths from `x` to `y`. -/
def IsLengthMetric (d : M → M → ℝ) : Prop :=
  ∀ x y : M, ∀ ε > 0, ∃ c : ℝ → M, ContinuousOn c (Set.Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    ∀ (N : ℕ) (t : ℕ → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ∑ i ∈ Finset.range N, d (c (t i)) (c (t (i + 1))) ≤ d x y + ε

/-- Locally CAT(0): every point has a ball which, with the induced metric, is CAT(0). -/
def IsLocallyCAT0 (d : M → M → ℝ) : Prop :=
  ∀ x : M, ∃ r > 0, IsCAT0On d {y | d x y < r}

end MetricOnM

/-! ## Reading theorems -/

/-- Theorem thm:main. -/
theorem reading_thm_main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E3 M),
      IsClosedConnOrient3 M ∧
      (∃ G : MetricCoords M, IsSmoothMetric G ∧ NoConjugatePoints G) ∧
      ¬ ∃ G : MetricCoords M, IsSmoothMetric G ∧ NonposCurv G := sorry

/-- The stronger obstruction after Theorem thm:main, for the same manifold: `π₁(M)` has no
proper cocompact isometric action on a nonempty proper CAT(0) space (any base point), and `M`
has no locally CAT(0) length metric inducing its topology. -/
theorem reading_thm_main_strong_obstruction :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E3 M),
      IsClosedConnOrient3 M ∧
      (∃ G : MetricCoords M, IsSmoothMetric G ∧ NoConjugatePoints G) ∧
      (¬ ∃ G : MetricCoords M, IsSmoothMetric G ∧ NonposCurv G) ∧
      (∀ x₀ : M, ¬ HasProperCocompactCAT0Action (FundamentalGroup M x₀)) ∧
      ¬ ∃ d : M → M → ℝ, IsMetricInducingTopology d ∧ IsLengthMetric d ∧ IsLocallyCAT0 d :=
  sorry

/-- The focal-point sentence, for the same manifold: it admits no metric without focal points. -/
theorem reading_thm_main_no_focal :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E3 M),
      IsClosedConnOrient3 M ∧
      (∃ G : MetricCoords M, IsSmoothMetric G ∧ NoConjugatePoints G) ∧
      (¬ ∃ G : MetricCoords M, IsSmoothMetric G ∧ NonposCurv G) ∧
      ¬ ∃ G : MetricCoords M, IsSmoothMetric G ∧ NoFocalPoints G := sorry

/-- Sentence: nonpositive sectional curvature implies no conjugate points. -/
theorem reading_nonpos_implies_noConj (M : Type) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] (G : MetricCoords M) (hG : IsSmoothMetric G)
    (hK : NonposCurv G) : NoConjugatePoints G := sorry

/-- Sentence: no focal points is stronger than no conjugate points. -/
theorem reading_noFocal_implies_noConj (M : Type) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] (G : MetricCoords M) (hG : IsSmoothMetric G)
    (hF : NoFocalPoints G) : NoConjugatePoints G := sorry

/-- Abstract. -/
theorem reading_abstract_conjpoints :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E3 M),
      IsClosedConnOrient3 M ∧
      (∃ G : MetricCoords M, IsSmoothMetric G ∧ NoConjugatePoints G) ∧
      ¬ ∃ G : MetricCoords M, IsSmoothMetric G ∧ NonposCurv G := sorry

end ConjPoints
end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A).

Manifold. "Closed connected orientable smooth three-manifold": `ChartedSpace` on
`EuclideanSpace ℝ (Fin 3)`, `IsManifold (𝓡 3) ∞` (smooth level `∞`, not analytic `⊤`),
`T2Space` (Mathlib's manifolds do not include Hausdorff; added as part of "manifold"),
`CompactSpace`, `ConnectedSpace` (includes nonempty), `BoundarylessManifold` (closed = compact
without boundary). Second countability follows from compactness. The manifold is bound by an
existential over `Type` (the constructed manifold, a gluing of two copies of a punctured torus
times a circle, lives in `Type`); the explicit construction of the excerpt is not formalized,
only the existence claim of Theorem thm:main.

Orientable. Mathlib has no orientation for manifolds (only a comment mentions it). I use: there
is a family of charts from the maximal `C^∞` atlas covering `M` whose transition maps have
positive Jacobian determinant at every point of every overlap. Transition maps between
maximal-atlas charts are smooth on the open overlap, so `fderiv` there is genuine.

Riemannian metric. No Mathlib Levi-Civita connection or curvature is used. A metric is a
function assigning to each chart a matrix field; on charts of the atlas it is `C^∞` (entrywise
`ContDiffOn ℝ ∞` on the open chart target), positive definite (`Matrix.PosDef`, which includes
symmetry), and satisfies the tensor law `g_e(ξ, ζ) = g_{e'}(Dτ ξ, Dτ ζ)` with `τ = e' ∘ e⁻¹`.
This is the usual notion of a smooth Riemannian metric expressed in the given atlas (values on
non-atlas charts are irrelevant). "Admits no C^∞ Riemannian metric" quantifies over all such
coordinate families for the given smooth structure.

Inverse matrix, derivatives. `(G e y)⁻¹` is applied only where `G e y` is positive definite,
hence invertible (no junk inverse). `fderiv` of `G`, of the Christoffel symbols, and of
transition maps is taken only at points of open sets on which these maps are smooth (chart
targets, overlaps), so it is the genuine derivative. `(2 : ℝ)⁻¹` is the coefficient one half.

Curvature. Christoffel symbols and the Riemann tensor are the standard chart formulas for the
Levi-Civita connection; with `R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_{[X,Y]}Z` the sectional curvature
is `⟨R(X,Y)Y, X⟩ / (|X|²|Y|² - ⟨X,Y⟩²)`. Since the denominator is positive for independent
`X, Y` and the numerator vanishes for dependent ones, "sectional curvature everywhere at most
zero" is stated division-free as `⟨R(X,Y)Y, X⟩ ≤ 0` for all `X, Y` at all points of all atlas
charts. The Riemann tensor is a tensor, so this is chart-independent.

Geodesics. Geodesics are maps `ℝ → M` (complete geodesics; a closed manifold is complete so
every geodesic extends to `ℝ`). In each atlas chart the coordinate curve is `C²` on the (open)
set of times spent in the chart and solves the geodesic equation. `deriv` is used only on open
time sets where the curve is `C²`, so the first and second derivatives are genuine.

Jacobi fields. Represented chartwise: a coordinate vector `J e t` for each atlas chart `e` and
time `t` with `γ t` in `e.source`, transforming by the differential of the transition maps.
The Jacobi equation `D_t² J + R(J, γ')γ' = 0` is written in coordinates as the linearization of
the geodesic equation, `ξ'' + (DΓ(c)·ξ)(c', c') + 2Γ(c)(c', ξ') = 0` (using the symmetry of
`Γ`); it is standard that these two are equivalent, and the linearized geodesic equation is
coordinate independent because it describes variation fields of geodesic variations. The value
of `J` at time `t` is read in the preferred chart `chartAt (γ t)`; by the transformation law,
vanishing does not depend on the chart. "Nonzero" means not identically zero. Constant
geodesics are included (Jacobi fields along them are linear, so no exception is needed).

No focal points (defined in the excerpt). Unit-speed: `g(γ', γ') = 1` at all times; normal:
`g(J, γ') = 0` at all times; `J(0) = 0`; nonzero; then for every `s > 0`, `|J|²` has a positive
derivative at `s`. The derivative is asserted to exist (`HasDerivAt`) rather than taken with
`deriv`, so non-differentiability cannot produce a junk value. `|J(r)|²` is computed in the
preferred chart at `γ r`, which is chart-independent pointwise.

CAT(0) (stronger obstruction). Mathlib has no CAT(0) spaces. A metric space is CAT(0) here iff
it is geodesic and every geodesic segment `[y,z]` satisfies the Bruhat–Tits CN inequality
`d(w, σ(t))² ≤ (1-t) d(w,y)² + t d(w,z)² - t(1-t) d(y,z)²` (with `σ(t)` the point at fraction
`t` of the segment) for every `w`; for geodesic spaces this is equivalent to the comparison
triangle definition (Bridson–Haefliger II.1.9). Proper action: for every compact `K`, only
finitely many group elements move a point of `K` into `K`. Cocompact: some compact `K` meets
every orbit. Isometric: `IsIsometricSMul`. The space is in `Type` (proper metric spaces are
separable, so this loses nothing). `π₁(M)` is `FundamentalGroup M x₀`; the statement is for
every base point (all are isomorphic since `M` is connected).

Locally CAT(0) length metric inducing the topology. Since `M` already carries its manifold
topology, a metric is a function `d` with the metric axioms whose open balls generate exactly
the given topology. Length metric: for all `x, y` and `ε > 0` some continuous path from `x` to
`y` has all partition sums at most `d(x,y) + ε` (so length, the supremum of partition sums,
is within `ε` of `d(x,y)`; length is always at least `d(x,y)`). Locally CAT(0): every point has
an open ball which with the induced metric is CAT(0) (in particular geodesic inside the ball).

Focal-point sentence. "The same manifold also admits no metric without focal points" is stated
together with the main conclusions for one existential manifold, so it refers to the same `M`.
The Ivanov–Kapovitch equivalence is cited, not claimed, and is not stated. The two general
sentences "nonpositive sectional curvature implies no conjugate points" and "no focal points is
stronger than no conjugate points" are stated as general theorems.

Abstract. Same content as Theorem thm:main (stated again as `reading_abstract_conjpoints`).
The construction details (gluing `h_2 = h_1 + f_1`, `f_2 = h_1`, the neck metric with
cometric `P`) are proof devices and are not stated.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

/-!
Blind reading B of O143, a three-manifold without conjugate points or nonpositive curvature.
Mathlib has no Levi-Civita connection or curvature, so metric components, Christoffel symbols
and the curvature tensor are defined in charts from the usual coordinate formulas.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ReaderB
namespace Conj

/-- Model space of a three-manifold. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The model with corners (no boundary, `range = univ`). -/
noncomputable abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

section Geometry

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]

/-- Orientable: an atlas of charts (members of the maximal atlas) covering `M` whose transition
maps have everywhere positive Jacobian determinant. -/
def IsOrientable : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M E3), (∀ e ∈ A, e ∈ IsManifold.maximalAtlas I3 ∞ M) ∧
    (∀ p : M, ∃ e ∈ A, p ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ (e.symm ≫ₕ e').source,
      0 < (fderiv ℝ (fun z => e' (e.symm z)) y).det

variable {M}

/-- Chart components `g_ij(y)` of the metric `g` (a family of bilinear forms on tangent spaces)
in the chart `extChartAt I3 x₀`, at the coordinate point `y`: the coordinate vector `∂_i` at
`φ.symm y` is `d(φ.symm)_y (e_i)`. -/
noncomputable def comp
    (g : ∀ p : M, TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ) (x₀ : M) (y : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => g ((extChartAt I3 x₀).symm y)
    (mfderiv 𝓘(ℝ, E3) I3 (extChartAt I3 x₀).symm y (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, E3) I3 (extChartAt I3 x₀).symm y (EuclideanSpace.single j 1))

/-- A smooth Riemannian metric: a symmetric positive definite bilinear form on each tangent
space whose components in every chart `extChartAt I3 x₀` are `C^∞` on the chart target. -/
structure RMetric (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] where
  g : ∀ p : M, TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ
  symm : ∀ p v w, g p v w = g p w v
  pos : ∀ p (v : TangentSpace I3 p), v ≠ 0 → 0 < g p v v
  smooth : ∀ (x₀ : M) (i j : Fin 3),
    ContDiffOn ℝ ∞ (fun y => comp g x₀ y i j) (extChartAt I3 x₀).target

variable (h : RMetric M)

/-- `∂_k g_ij` in the chart at `x₀`. -/
noncomputable def dg (x₀ : M) (y : E3) (k i j : Fin 3) : ℝ :=
  fderiv ℝ (fun z => comp h.g x₀ z i j) y (EuclideanSpace.single k 1)

/-- Christoffel symbols `Γ^k_ij = ½ ∑_l g^{kl} (∂_i g_jl + ∂_j g_il - ∂_l g_ij)` in the chart at
`x₀` (`g^{kl}` the inverse matrix, which exists: positive definiteness). -/
noncomputable def Gam (x₀ : M) (y : E3) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l, ((comp h.g x₀ y)⁻¹ k l) *
    (dg h x₀ y i j l + dg h x₀ y j i l - dg h x₀ y l i j)

/-- `∂_j Γ^l_{ik}`. -/
noncomputable def dGam (x₀ : M) (y : E3) (j l i k : Fin 3) : ℝ :=
  fderiv ℝ (fun z => Gam h x₀ z l i k) y (EuclideanSpace.single j 1)

/-- Riemann tensor `R^l_{ijk}` (`R(∂_j,∂_k)∂_i = ∑_l R^l_{ijk} ∂_l`,
`R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_{[X,Y]}Z`). -/
noncomputable def Riem (x₀ : M) (y : E3) (l i j k : Fin 3) : ℝ :=
  dGam h x₀ y j l i k - dGam h x₀ y k l i j +
    ∑ m, (Gam h x₀ y l j m * Gam h x₀ y m i k - Gam h x₀ y l k m * Gam h x₀ y m i j)

/-- `⟨R(X,Y)Y,X⟩` at the coordinate point `y` of the chart at `x₀`
(`= ∑ g_lm X^m X^j Y^k Y^i R^l_{ijk}`). Sectional curvature of the plane spanned by independent
`X,Y` is this divided by `|X|²|Y|² - ⟨X,Y⟩² > 0`. -/
noncomputable def rm (x₀ : M) (y : E3) (X Y : E3) : ℝ :=
  ∑ l, ∑ m, ∑ i, ∑ j, ∑ k,
    (comp h.g x₀ y l m) * X m * X j * Y k * Y i * Riem h x₀ y l i j k

/-- Sectional curvature `≤ 0` everywhere: in every chart, at every point, `⟨R(X,Y)Y,X⟩ ≤ 0`
for all `X, Y` (for dependent `X,Y` this expression is 0, so it is exactly `K ≤ 0` on every
2-plane, the denominator being positive). -/
def NonposCurv : Prop :=
  ∀ (x₀ : M), ∀ y ∈ (extChartAt I3 x₀).target, ∀ X Y : E3, rm h x₀ y X Y ≤ 0

/-- `γ : ℝ → M` is a geodesic of `h`: continuous, and in the chart at `γ t₀` the coordinate
curve `c = φ ∘ γ` is `C²` at `t₀` and satisfies `c'' + Γ(c', c') = 0` at `t₀`, for every `t₀`. -/
def IsGeodesic (γ : ℝ → M) : Prop :=
  Continuous γ ∧ ∀ t₀ : ℝ,
    ContDiffAt ℝ 2 (fun t => extChartAt I3 (γ t₀) (γ t)) t₀ ∧
    ∀ k : Fin 3,
      deriv (deriv (fun t => extChartAt I3 (γ t₀) (γ t))) t₀ k =
        - ∑ i, ∑ j, Gam h (γ t₀) (extChartAt I3 (γ t₀) (γ t₀)) k i j *
            deriv (fun t => extChartAt I3 (γ t₀) (γ t)) t₀ i *
            deriv (fun t => extChartAt I3 (γ t₀) (γ t)) t₀ j

/-- A smooth variation `H : ℝ → ℝ → M` (`H s t`) all of whose curves `t ↦ H s t` are geodesics. -/
def IsGeodesicVariation (H : ℝ → ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I3 ∞ (fun p : ℝ × ℝ => H p.1 p.2) ∧ ∀ s, IsGeodesic h (H s)

/-- The Jacobi field along `γ = H 0` of the variation `H`: `J(t) = ∂_s H(s,t)|_{s=0}`. -/
noncomputable def jacobi (H : ℝ → ℝ → M) (t : ℝ) : TangentSpace I3 (H 0 t) :=
  mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 (1 : ℝ)

/-- No conjugate points: no Jacobi field along a geodesic that is nonzero somewhere vanishes at
two distinct times. -/
def NoConjugatePoints : Prop :=
  ∀ H : ℝ → ℝ → M, IsGeodesicVariation h H → ∀ a b : ℝ, a ≠ b →
    jacobi H a = 0 → jacobi H b = 0 → ∀ t, jacobi H t = 0

/-- No focal points: for every geodesic variation with unit speed central geodesic, normal
Jacobi field `J` (nonzero somewhere) with `J(0)=0`, `d/ds |J|² > 0` for `s > 0`. -/
def NoFocalPoints : Prop :=
  ∀ H : ℝ → ℝ → M, IsGeodesicVariation h H →
    (∀ s, h.g (H 0 s) (mfderiv 𝓘(ℝ, ℝ) I3 (H 0) s (1 : ℝ))
                      (mfderiv 𝓘(ℝ, ℝ) I3 (H 0) s (1 : ℝ)) = 1) →
    (∀ s, h.g (H 0 s) (jacobi H s) (mfderiv 𝓘(ℝ, ℝ) I3 (H 0) s (1 : ℝ)) = 0) →
    jacobi H 0 = 0 → (∃ t, jacobi H t ≠ 0) →
    ∀ s, 0 < s → 0 < deriv (fun r => h.g (H 0 r) (jacobi H r) (jacobi H r)) s

end Geometry

/-- Closed, connected, orientable smooth three-manifold. -/
structure ClosedOrientable3 (M : Type*) [TopologicalSpace M] [ChartedSpace E3 M] : Prop where
  manifold : IsManifold I3 ∞ M
  hausdorff : T2Space M
  compact : CompactSpace M
  connected : ConnectedSpace M
  boundaryless : BoundarylessManifold I3 M

/-- Theorem `thm:main`. -/
theorem reading_thm_main :
    ∃ (M : Type) (t : TopologicalSpace M) (c : ChartedSpace E3 M) (hm : IsManifold I3 ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientable M ∧
      (∃ h : RMetric M, NoConjugatePoints h) ∧
      ¬ ∃ h : RMetric M, NonposCurv h := sorry

/-- Abstract: the same statement, as the abstract words it. -/
theorem reading_abstract :
    ∃ (M : Type) (t : TopologicalSpace M) (c : ChartedSpace E3 M) (hm : IsManifold I3 ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientable M ∧
      (∃ h : RMetric M, NoConjugatePoints h) ∧
      ∀ h : RMetric M, ¬ NonposCurv h := sorry

/-- The sentence on focal points: the same manifold admits no metric without focal points. -/
theorem reading_no_focal :
    ∃ (M : Type) (t : TopologicalSpace M) (c : ChartedSpace E3 M) (hm : IsManifold I3 ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientable M ∧
      (∃ h : RMetric M, NoConjugatePoints h) ∧
      ¬ ∃ h : RMetric M, NoFocalPoints h := sorry

/-- CAT(0), for a metric space: geodesic (any two points are joined by a segment isometric to
`[0, d]`) and the Bruhat-Tits CN inequality for midpoints (Bridson-Haefliger, II.1.9(1):
a geodesic space satisfies CAT(0) iff CN holds; used because Euclidean comparison triangles are
not available in Mathlib). -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y), dist (γ s) (γ t) = |s - t|) ∧
  ∀ p a b m : X, dist a m = dist a b / 2 → dist b m = dist a b / 2 →
    dist p m ^ 2 ≤ (dist p a ^ 2 + dist p b ^ 2) / 2 - dist a b ^ 2 / 4

/-- A group action by isometries is proper: for each compact `K`, only finitely many group
elements move `K` to meet itself. Cocompact: some compact set has translates covering `X`. -/
def ProperCocompact (Γ X : Type*) [Group Γ] [MetricSpace X] (ρ : Γ →* (X ≃ᵢ X)) : Prop :=
  (∀ K : Set X, IsCompact K → {γ : Γ | ((ρ γ) '' K ∩ K).Nonempty}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ ⋃ γ : Γ, (ρ γ) '' K = univ

/-- Stronger obstruction 1: `π₁(M)` has no proper cocompact isometric action on a nonempty
proper (closed balls compact) CAT(0) space, for the manifold of the theorem. -/
theorem reading_no_cat0_action :
    ∃ (M : Type) (t : TopologicalSpace M) (c : ChartedSpace E3 M) (hm : IsManifold I3 ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientable M ∧
      (∃ h : RMetric M, NoConjugatePoints h) ∧
      (¬ ∃ h : RMetric M, NonposCurv h) ∧
      ∀ (x₀ : M) (X : Type) (_ : MetricSpace X) (_ : ProperSpace X) (_ : Nonempty X),
        IsCAT0 X → ∀ ρ : FundamentalGroup M x₀ →* (X ≃ᵢ X),
          ¬ ProperCocompact (FundamentalGroup M x₀) X ρ := sorry

/-- A metric space is a length space if the distance is the infimum of lengths of continuous
curves (length = total variation with respect to `edist`, in `[0,∞]`). -/
def IsLengthMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, edist x y = ⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc 0 1)) (_ : γ 0 = x) (_ : γ 1 = y),
    eVariationOn γ (Icc 0 1)

/-- Locally CAT(0): every point has a ball which, with the induced metric, is CAT(0). -/
def IsLocallyCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r > 0, IsCAT0 (ball x r)

/-- Stronger obstruction 2 (Corollary `cor:no-local-cat0`): `M` admits no locally CAT(0) length
metric inducing its topology. -/
theorem reading_no_local_cat0 :
    ∃ (M : Type) (t : TopologicalSpace M) (c : ChartedSpace E3 M) (hm : IsManifold I3 ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ BoundarylessManifold I3 M ∧
      IsOrientable M ∧
      (∃ h : RMetric M, NoConjugatePoints h) ∧
      (¬ ∃ h : RMetric M, NonposCurv h) ∧
      ∀ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = t →
        ¬ (@IsLengthMetric M d ∧ @IsLocallyCAT0 M d) := sorry

end Conj
end ReaderB

/-
AMBIGUITIES AND CHOICES

1. Manifold: `M : Type` with `TopologicalSpace`, `ChartedSpace E3 M` (E3 = Euclidean ℝ³),
   `IsManifold 𝓘(ℝ,E3) ∞ M` (C^∞ atlas; `∞` from `open scoped ContDiff`, never `⊤`),
   `T2Space`, `CompactSpace`, `ConnectedSpace`, `BoundarylessManifold`. The model with corners
   is `𝓘(ℝ, E3)` (no boundary, so `BoundarylessManifold` is automatic; kept for fidelity).
   Second countability follows from compact + Hausdorff + locally Euclidean.
   The existential `∃ (t : TopologicalSpace M) (c : ChartedSpace ..)` brings the instances
   into scope as local instances.
2. Orientable: an atlas inside the maximal smooth atlas, covering `M`, with transition maps
   of positive Jacobian determinant. (`fderiv` of the transition at points of the transition
   domain, which is open, where it is differentiable: no junk.) "Closed" = compact without
   boundary.
3. Riemannian metric `RMetric`: a symmetric positive definite bilinear form field on Mathlib's
   `TangentSpace`, smooth iff all chart components `g_ij` are `ContDiffOn ℝ ∞` on every chart
   target. Chart components use `mfderiv` of the chart inverse; this is the usual
   `g(∂_i, ∂_j)`. This is equivalent to smoothness of the section `g`.
4. Curvature: Mathlib has no Levi-Civita connection; Christoffel symbols and the Riemann
   tensor are given by the textbook coordinate formulas (Koszul formula in coordinates;
   `R(X,Y)Z = ∇_X∇_Y Z - ∇_Y∇_X Z - ∇_{[X,Y]} Z`; sectional curvature
   `⟨R(X,Y)Y,X⟩/(|X|²|Y|²-⟨X,Y⟩²)`). These are the usual notions; the expression
   `R(X,Y,Y,X)` is a tensor, hence chart-independent, so "in every chart at every point" and
   "in one chart at each point" agree. `NonposCurv` is `⟨R(X,Y)Y,X⟩ ≤ 0 ∀ X Y` to avoid the
   division by the denominator (positive iff independent; zero numerator when dependent).
   `fderiv` of `g_ij` and of `Γ` is used where those are `C^∞` (metric smooth on the open chart
   target, inverse matrix smooth), so no junk derivative. `(comp ...)⁻¹` is the matrix inverse
   (`Matrix.inv`, junk only for singular matrices; positive definite is nonsingular).
5. Geodesics: `γ : ℝ → M` continuous, with, for each `t₀`, the geodesic equation in the chart
   at `γ t₀` holding at `t₀` (with `C²` of the coordinate curve at `t₀` to make `deriv` honest).
   The equation is covariant, so using the chart centred at the point is the usual local
   condition. Geodesics defined on all of `ℝ` (complete, since `M` is compact; the only
   geodesics ever used are variations parametrized by `ℝ`).
6. Jacobi fields: defined as variation fields of smooth families of geodesics
   (`IsGeodesicVariation`), `J(t) = d/ds H(s,t)|₀` as `mfderiv` (chart free, no junk, `H` is
   smooth). On a complete manifold every Jacobi field vanishing at a time `a` (the only case
   in "vanishes at two times") is such a variation field (`exp_{γ(a)}` variation), so this equals
   the Jacobi-equation definition for conjugate points; I did not use the ODE to avoid gluing
   charts along the whole geodesic. "Nonzero Jacobi field" is: nonzero at some time.
   `a ≠ b` for the two vanishing times. (A reparametrized/constant geodesic is allowed.)
7. Focal points: as printed: unit speed geodesic (`g(γ',γ') = 1`), normal field
   (`g(J,γ') = 0`), `J(0) = 0`, nonzero field, and derivative of `|J|²` positive for `s > 0`;
   `deriv` of `r ↦ g(J r, J r)` which is smooth since `H` is. The claim is "admits no metric
   without focal points", stated for the same manifold with the same extra clauses.
8. Theorem `thm:main` is an existence statement (the manifold is the one constructed in the
   paper). Both the existence of `M` and of the metric are inside one `∃ M`, with the
   hypothesis-free negative on the same smooth structure and orientation-independent.
   `reading_abstract` is the same sentence (with `∀ h, ¬`).
9. CAT(0): `IsCAT0` = geodesic space + CN inequality (equivalent to the triangle comparison for
   geodesic spaces, Bridson-Haefliger II.1.9(1)); I could not state the comparison-triangle
   definition without building Euclidean comparison triangles. The "any `m` with
   `d(a,m) = d(b,m) = d(a,b)/2`" form is used (unique midpoints in CAT(0) spaces).
   "Proper" space: `ProperSpace`. The action of `π₁(M)` is a group homomorphism to the isometry
   group `X ≃ᵢ X` ("isometric action"); proper: finitely many `γ` with `γK ∩ K ≠ ∅` for compact
   `K`; cocompact: the translates of one compact set cover. `π₁(M)` is Mathlib's
   `FundamentalGroup M x₀` for each basepoint `x₀` (a group via its monoid-of-automorphisms
   structure; it is `End` in the fundamental groupoid, all of whose elements are invertible).
10. "No locally CAT(0) length metric inducing the topology": a `MetricSpace M` structure whose
   topology is the given one (`d.toUniformSpace.toTopologicalSpace = t`); length metric
   (`IsLengthMetric`) `edist x y = ⨅ γ, eVariationOn γ [0,1]` over continuous curves from `x`
   to `y` (in `ℝ≥0∞`, empty infimum is `⊤`, so no junk). Locally CAT(0): each point has a ball that,
   as a metric subspace, is CAT(0) in the sense of item 9 (B-H II.1.1).
   I did NOT show or assume that this follows from the action statement.
11. Obstruction statements are conjoined with the main properties for the SAME `M`, because the
   source's "the group π₁(M)" refers to that manifold; separate existentials would not be the
   same manifold. This makes the theorems stronger-sentences-with-main-claim.
12. The excerpt does not contain the proofs or the concrete manifold (a graph manifold from
   two copies of `Σ × S¹`), so the statements are existential, not about a named `M`.
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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

end WrapC
