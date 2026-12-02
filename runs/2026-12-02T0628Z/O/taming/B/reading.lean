import Mathlib

namespace ReaderB

open scoped Manifold ContDiff
open Set

/-- Euclidean model space of a four-manifold. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Defs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X]

/-- A closed connected smooth real four-manifold (Mathlib's notions): `X` is Hausdorff,
second countable, compact, connected, charted over `ℝ^4` (model with corners `𝓡 4`, which has
no boundary), with smooth (`C^∞`) transition maps. "Closed" = compact without boundary. -/
class ClosedConnectedSmooth4Manifold (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] : Prop where
  t2 : T2Space X
  secondCountable : SecondCountableTopology X
  compact : CompactSpace X
  connected : ConnectedSpace X
  smooth : IsManifold (𝓡 4) ∞ X

/-- A (real, continuous, alternating) `k`-form on `X`, not yet required smooth: a choice of
alternating `k`-linear form on each tangent space. -/
abbrev Form (k : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] : Type _ :=
  ∀ x : X, TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ

/-- The coordinate expression of a `k`-form `om` in the extended chart at `x₀`, as a function
on the model space: `y ↦ om_{(extChartAt x₀).symm y} ∘ (d (extChartAt x₀).symm)_y`.
This is the pullback of `om` under the inverse chart, a map `E4 → E4 [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable def loc {k : ℕ} (om : Form k X) (x₀ : X) (y : E4) : E4 [⋀^Fin k]→L[ℝ] ℝ :=
  (om ((extChartAt (𝓡 4) x₀).symm y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) x₀).symm y)

/-- Smoothness of a `k`-form: all its coordinate expressions are `C^∞` on the (open) range of
the corresponding extended chart. (Equivalent to smoothness as a section of the bundle of
alternating forms.) -/
def IsSmoothForm {k : ℕ} (om : Form k X) : Prop :=
  ∀ x₀ : X, ContDiffOn ℝ ∞ (loc om x₀) (extChartAt (𝓡 4) x₀).target

/-- Closedness `dom = 0` of a smooth `(k)`-form, computed in charts via the exterior derivative
`extDeriv` of Mathlib on the model space (which commutes with pullbacks): in every extended
chart, `extDeriv` of the coordinate expression vanishes on the chart's range.
Only meaningful for smooth `om` (for non-smooth `om`, `extDeriv` is junk), so it is always
used together with `IsSmoothForm`. -/
def IsClosedForm {k : ℕ} (om : Form k X) : Prop :=
  ∀ x₀ : X, ∀ y ∈ (extChartAt (𝓡 4) x₀).target, extDeriv (loc om x₀) y = 0

/-- `om = dα` for a `1`-form `α`, in charts: the coordinate expression of `om` is the exterior derivative of
that of `α`, on the chart ranges. Only meaningful for smooth `α`. -/
def IsDeriv (om : Form 2 X) (α : Form 1 X) : Prop :=
  ∀ x₀ : X, ∀ y ∈ (extChartAt (𝓡 4) x₀).target, loc om x₀ y = extDeriv (loc α x₀) y

/-- De Rham equivalence of two-forms: `om₁ - om₂ = dβ` for a smooth `1`-form `β`. -/
def DeRhamEquiv (om₁ om₂ : Form 2 X) : Prop :=
  ∃ β : Form 1 X, IsSmoothForm β ∧ IsDeriv (om₁ - om₂) β

/-- A smooth real two-form is *symplectic* if it is smooth, closed and nondegenerate. -/
def IsSymplectic (om : Form 2 X) : Prop :=
  IsSmoothForm om ∧ IsClosedForm om ∧
    ∀ x : X, ∀ v : TangentSpace (𝓡 4) x, v ≠ 0 → ∃ w : TangentSpace (𝓡 4) x, om x ![v, w] ≠ 0

/-- An almost complex structure: a field `J_x` of linear endomorphisms of the tangent spaces
with `J² = -1`. -/
structure AlmostComplex (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] where
  J : ∀ x : X, TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x
  sq : ∀ x (v : TangentSpace (𝓡 4) x), J x (J x v) = -v

/-- Coordinate expression of `J` in the extended chart at `x₀`:
`y ↦ (d chart) ∘ J ∘ (d chart.symm)`, a map `E4 → (E4 →L[ℝ] E4)`. -/
noncomputable def AlmostComplex.loc (J : AlmostComplex X) (x₀ : X) (y : E4) : E4 →L[ℝ] E4 :=
  (mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) x₀) ((extChartAt (𝓡 4) x₀).symm y)).comp
    ((J.J ((extChartAt (𝓡 4) x₀).symm y)).comp
      (mfderiv 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) x₀).symm y))

/-- A smooth almost complex structure: all coordinate expressions are `C^∞`. -/
def AlmostComplex.IsSmooth (J : AlmostComplex X) : Prop :=
  ∀ x₀ : X, ContDiffOn ℝ ∞ (J.loc x₀) (extChartAt (𝓡 4) x₀).target

/-- `om` tames `J`: `om(v, Jv) > 0` for every nonzero tangent vector `v`. -/
def Tames (om : Form 2 X) (J : AlmostComplex X) : Prop :=
  ∀ x : X, ∀ v : TangentSpace (𝓡 4) x, v ≠ 0 → 0 < om x ![v, J.J x v]

/-- `om` is compatible with `J`: tames `J` and `om(Ju, Jv) = om(u, v)`. -/
def Compatible (om : Form 2 X) (J : AlmostComplex X) : Prop :=
  Tames om J ∧ ∀ x : X, ∀ u v : TangentSpace (𝓡 4) x, om x ![J.J x u, J.J x v] = om x ![u, v]

/-- `α` is `J`-anti-invariant: `α(Ju, Jv) = -α(u, v)`. -/
def AntiInvariant (α : Form 2 X) (J : AlmostComplex X) : Prop :=
  ∀ x : X, ∀ u v : TangentSpace (𝓡 4) x, α x ![J.J x u, J.J x v] = -α x ![u, v]

end Defs

section Claims

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X]

/-- Theorem 1.1. -/
theorem reading_main [ClosedConnectedSmooth4Manifold X] (J : AlmostComplex X) (hJ : J.IsSmooth)
    (h : ∃ om : Form 2 X, IsSymplectic om ∧ Tames om J) :
    ∃ η : Form 2 X, IsSymplectic η ∧ Compatible η J := sorry

/-- Corollary 1.2, the cone identity `𝒦ᵗ_J = 𝒦ᶜ_J + H⁻_J`, phrased at the level of
representatives: a de Rham class (represented by any smooth closed two-form `om`) lies in the
taming cone iff it is the class of a sum `η + α` of a compatible symplectic form `η` and a smooth closed
`J`-anti-invariant two-form `α`. -/
theorem reading_cones [ClosedConnectedSmooth4Manifold X] (J : AlmostComplex X) (hJ : J.IsSmooth)
    (h : ∃ om : Form 2 X, IsSymplectic om ∧ Tames om J) (om : Form 2 X)
    (hom : IsSmoothForm om ∧ IsClosedForm om) :
    (∃ om' : Form 2 X, IsSymplectic om' ∧ Tames om' J ∧ DeRhamEquiv om om') ↔
    (∃ η α : Form 2 X, IsSymplectic η ∧ Compatible η J ∧ IsSmoothForm α ∧ IsClosedForm α ∧
        AntiInvariant α J ∧ DeRhamEquiv om (η + α)) := sorry

end Claims

/-!
Ambiguities and choices.

* Manifold: Mathlib has no bundled "closed manifold"; I use `ChartedSpace E4 X` with
  `E4 = EuclideanSpace ℝ (Fin 4)` and `IsManifold (𝓡 4) ∞ X` (model with corners `𝓡 4` has no
  boundary), plus `T2Space`, `SecondCountableTopology`, `CompactSpace`, `ConnectedSpace`.
  "Closed" = compact and boundaryless. Smooth means `C^∞`. The text's "smooth" for forms,
  almost complex structures: `C^∞`.
* Variable names: `om` stands for the text's `ω` (which is reserved notation under `open scoped ContDiff`).
* Nothing about orientability is assumed (the text assumes none; orientation "induced by `J`"
  is only used for `b₂⁺`).
* Two-forms: `Form 2 X` is a section of the bundle of alternating continuous real bilinear forms
  on tangent spaces, with no regularity; smoothness and closedness are separate predicates.
  `Form k` is generic in `k` so that `1`-forms can express exactness.
* Smoothness of a two-form (and of `J`): `IsSmoothForm` says that for every base point `x₀`, the
  coordinate expression (pullback under the inverse of the extended chart at `x₀`, using
  Mathlib's `mfderiv` of the chart inverse) is `ContDiffOn ℝ ∞` on the chart's range
  `(extChartAt _ x₀).target`. Since the atlas used is the maximal one, this agrees with
  smoothness as a section. The `mfderiv` of the chart inverse on the chart's range is genuinely
  differentiable (no junk): it is a smooth map from the range of the chart.
* Closedness of a two-form: `dom = 0` computed in each of these chart pullbacks via Mathlib's
  `extDeriv` on the Euclidean model space; `extDeriv` is junk (zero) where the form is
  non-differentiable, so closedness is only ever combined with smoothness in the statements
  (`IsSymplectic` includes both). The exterior derivative commutes with pullback, so this is
  the usual `dom = 0`.
* Symplectic: smooth, closed, nondegenerate (`∀ v ≠ 0, ∃ w, om(v,w) ≠ 0`).
* Taming: `0 < om(v, Jv)` for all nonzero tangent `v`. Compatible: tames and `J`-invariant. Following
  the text ("compatible if, in addition, om(Ju,Jv)=om(u,v)"), compatible includes taming; hence
  `IsSymplectic ∧ Compatible` means a symplectic compatible form.
* `AlmostComplex` is a pointwise-defined endomorphism field with `J² = -1`; smooth almost
  complex structure is the separate predicate `IsSmooth` (coordinate expression
  `d chart ∘ J ∘ d chart.symm` is `C^∞`).
* In `reading_main` the hypothesis "tamed by a symplectic form" is `∃ om, IsSymplectic om ∧ Tames om J`
  (om smooth, as the text's symplectic is "smooth real two-form ... nondegenerate and closed").
  Conclusion: `∃ η, IsSymplectic η ∧ Compatible η J`.
* Corollary 1.2: the excerpt does NOT pin down: the de Rham cohomology `H²(X;ℝ)` (no
  definition, Mathlib has none on manifolds), the orientation induced by `J`, the intersection
  form and `b₂⁺`, nor "Li and Zhang's cone comparison". I formalize only the cone identity
  `𝒦ᵗ = 𝒦ᶜ + H⁻` at the level of representatives, using the de Rham equivalence
  `om₁ ~ om₂ ⇔ om₁ - om₂ = dβ` for a smooth one-form `β` (`DeRhamEquiv`, `d` again via
  `extDeriv` in charts); the Minkowski sum is the existence of a decomposition of the
  representative (the sum of two closed forms is closed; the class of `η + α` is the sum of classes).
  Because classes are those of arbitrary smooth closed forms `om` and `H⁻_J` is the set of classes
  of closed anti-invariant forms, this iff is the cone identity. The part "if `b₂⁺(X) = 1` then
  `𝒦ᵗ = 𝒦ᶜ`, and every taming symplectic `om` has a compatible symplectic `η` with `[η] = [om]`"
  is NOT formalized (needs the intersection form, wedge and integration); a faithful
  statement would need `b₂⁺`, which the excerpt does not define.
* Orientation: the excerpt says "give `X` the orientation induced by `J`" without defining it;
  it is not used in the cone identity as I state it.
* `H_J^-` is described as a "subspace represented by smooth closed forms ..."; rendered as the
  set of classes of closed anti-invariant forms.
* Exactness `om₁ - om₂ = dβ` uses subtraction in the pi-type of forms (pointwise), not junk.
-/

end ReaderB
