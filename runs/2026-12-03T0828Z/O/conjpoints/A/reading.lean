import Mathlib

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
