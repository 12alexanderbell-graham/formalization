import Mathlib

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
