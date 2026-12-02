import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of taming, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/taming/A/reading.lean

/-!
# Reader A: O95, taming implies compatibility on four-manifolds

Blind reading of the introduction: smooth almost complex structures, smooth real two-forms,
symplectic, taming, compatible, the main theorem and (as far as the excerpt defines its terms)
the corollary on taming and compatible cones.

Smoothness and the exterior derivative are expressed in the preferred charts of the manifold:
a tangent vector at `x` is stored by Mathlib in the coordinates of `chartAt x`, and
`tangentCoordChange` converts between chart coordinates.
-/

namespace ReaderA

open scoped Manifold
open Set

/-- The model space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The smoothness exponent `C^∞` (that is `(⊤ : ℕ∞)`, not the analytic top element). -/
abbrev Cinf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) Cinf X]

/-! ## Local representatives in the preferred chart at `y` -/

/-- The local representative, in the chart at `y`, of a field of endomorphisms of the tangent
spaces: at the coordinate point `z` (point `p = chart⁻¹ z`), it is
`(chart-y coords ← chart-p coords) ∘ A p ∘ (chart-p coords ← chart-y coords)`. -/
noncomputable def chartRepEnd
    (A : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x) (y : X) (z : E4) :
    E4 →L[ℝ] E4 :=
  let p := (extChartAt (𝓡 4) y).symm z
  (tangentCoordChange (𝓡 4) p y p).comp ((A p).comp (tangentCoordChange (𝓡 4) y p p))

/-- Local representative in the chart at `y` of a field of bilinear forms on tangent spaces. -/
noncomputable def chartRep2
    (B : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) (y : X)
    (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let p := (extChartAt (𝓡 4) y).symm z
  let Bp : E4 →L[ℝ] E4 →L[ℝ] ℝ := B p
  Bp.bilinearComp (tangentCoordChange (𝓡 4) y p p) (tangentCoordChange (𝓡 4) y p p)

/-- Local representative in the chart at `y` of a field of linear forms on tangent spaces. -/
noncomputable def chartRep1
    (a : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] ℝ) (y : X) (z : E4) : E4 →L[ℝ] ℝ :=
  let p := (extChartAt (𝓡 4) y).symm z
  (a p).comp (tangentCoordChange (𝓡 4) y p p)

/-! ## Almost complex structures and two-forms -/

/-- A smooth almost complex structure: `J x` is an `ℝ`-linear endomorphism of `T_x X` with
`J² = -1`, depending smoothly (`C^∞`) on the point in every preferred chart. -/
structure AlmostComplexStructure where
  J : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x
  sq : ∀ (x : X) (v : TangentSpace (𝓡 4) x), J x (J x v) = -v
  smooth : ∀ y : X, ContDiffOn ℝ Cinf (chartRepEnd X J y) (extChartAt (𝓡 4) y).target

/-- A real two-form: a field of antisymmetric real bilinear forms on the tangent spaces. -/
structure TwoForm where
  ω : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ
  antisymm : ∀ (x : X) (u v : TangentSpace (𝓡 4) x), ω x u v = -ω x v u

/-- A real one-form: a field of real linear forms on the tangent spaces. -/
structure OneForm where
  a : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] ℝ

variable {X}

/-- Sum of two-forms. -/
noncomputable def TwoForm.add (ω₁ ω₂ : TwoForm X) : TwoForm X where
  ω x := ω₁.ω x + ω₂.ω x
  antisymm x u v := by
    simp only [_root_.add_apply]
    rw [ω₁.antisymm x u v, ω₂.antisymm x u v]
    abel

/-- Smoothness of a two-form: its local representative in every preferred chart is `C^∞` on
the chart's target (an open subset of `ℝ⁴`). -/
def TwoForm.IsSmooth (ω : TwoForm X) : Prop :=
  ∀ y : X, ContDiffOn ℝ Cinf (chartRep2 X ω.ω y) (extChartAt (𝓡 4) y).target

/-- Smoothness of a one-form, in the same sense. -/
def OneForm.IsSmooth (α : OneForm X) : Prop :=
  ∀ y : X, ContDiffOn ℝ Cinf (chartRep1 X α.a y) (extChartAt (𝓡 4) y).target

/-- `dω` in the chart at `y`, at coordinate point `z`, on coordinate vectors `u v w`:
`(D_u ω)(v,w) - (D_v ω)(u,w) + (D_w ω)(u,v)`. -/
noncomputable def TwoForm.dChart (ω : TwoForm X) (y : X) (z u v w : E4) : ℝ :=
  fderiv ℝ (chartRep2 X ω.ω y) z u v w - fderiv ℝ (chartRep2 X ω.ω y) z v u w +
    fderiv ℝ (chartRep2 X ω.ω y) z w u v

/-- `dα` in the chart at `y`: `(D_u α)(v) - (D_v α)(u)`. -/
noncomputable def OneForm.dChart (α : OneForm X) (y : X) (z u v : E4) : ℝ :=
  fderiv ℝ (chartRep1 X α.a y) z u v - fderiv ℝ (chartRep1 X α.a y) z v u

/-- Closedness `dω = 0` of a smooth two-form, checked in every preferred chart.  Smoothness is
part of the definition, so `fderiv` is only ever applied to a smooth function on an open set. -/
def TwoForm.IsClosed (ω : TwoForm X) : Prop :=
  ω.IsSmooth ∧ ∀ y : X, ∀ z ∈ (extChartAt (𝓡 4) y).target, ∀ u v w : E4,
    ω.dChart y z u v w = 0

/-- Nondegeneracy at every point. -/
def TwoForm.Nondegenerate (ω : TwoForm X) : Prop :=
  ∀ (x : X) (u : TangentSpace (𝓡 4) x), u ≠ 0 → ∃ v : TangentSpace (𝓡 4) x, ω.ω x u v ≠ 0

/-- A smooth real two-form is symplectic if it is nondegenerate and closed. -/
def TwoForm.IsSymplectic (ω : TwoForm X) : Prop :=
  ω.IsSmooth ∧ ω.Nondegenerate ∧ ω.IsClosed

/-- `ω` tames `J`: `ω(v, Jv) > 0` for every nonzero tangent vector `v`. -/
def TwoForm.Tames (ω : TwoForm X) (J : AlmostComplexStructure X) : Prop :=
  ∀ (x : X) (v : TangentSpace (𝓡 4) x), v ≠ 0 → 0 < ω.ω x v (J.J x v)

/-- `ω` is compatible with `J`: it tames `J` and, in addition, `ω(Ju, Jv) = ω(u, v)`. -/
def TwoForm.Compatible (ω : TwoForm X) (J : AlmostComplexStructure X) : Prop :=
  ω.Tames J ∧ ∀ (x : X) (u v : TangentSpace (𝓡 4) x), ω.ω x (J.J x u) (J.J x v) = ω.ω x u v

/-- `J`-anti-invariance: `α(Ju, Jv) = -α(u, v)`. -/
def TwoForm.AntiInvariant (α : TwoForm X) (J : AlmostComplexStructure X) : Prop :=
  ∀ (x : X) (u v : TangentSpace (𝓡 4) x), α.ω x (J.J x u) (J.J x v) = -α.ω x u v

/-- Same real de Rham class: `ω - ω' = dβ` for a global smooth one-form `β`, the identity being
checked in every preferred chart. -/
def TwoForm.Cohomologous (ω ω' : TwoForm X) : Prop :=
  ∃ β : OneForm X, β.IsSmooth ∧ ∀ y : X, ∀ z ∈ (extChartAt (𝓡 4) y).target, ∀ u v : E4,
    chartRep2 X ω.ω y z u v - chartRep2 X ω'.ω y z u v = β.dChart y z u v

/-! ## The main theorem -/

/-- Theorem 1.1 (thm:main).  "Closed connected smooth real four-manifold": a Hausdorff,
compact, connected topological space with an atlas modelled on `ℝ⁴` (no boundary, since the
model is the whole of `ℝ⁴`) whose transition maps are `C^∞`. -/
theorem reading_main [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (J : AlmostComplexStructure X)
    (hJ : ∃ ω : TwoForm X, ω.IsSymplectic ∧ ω.Tames J) :
    ∃ ω : TwoForm X, ω.IsSymplectic ∧ ω.Compatible J := sorry

/-! ## The cone corollary, as far as the excerpt defines its terms -/

/-- Membership of the class of `ω` in `𝒦_J^t`: some `J`-taming symplectic form is cohomologous
to `ω`. -/
def InTamingCone (J : AlmostComplexStructure X) (ω : TwoForm X) : Prop :=
  ∃ τ : TwoForm X, τ.IsSymplectic ∧ τ.Tames J ∧ τ.Cohomologous ω

/-- Membership of the class of `ω` in `𝒦_J^c`. -/
def InCompatibleCone (J : AlmostComplexStructure X) (ω : TwoForm X) : Prop :=
  ∃ κ : TwoForm X, κ.IsSymplectic ∧ κ.Compatible J ∧ κ.Cohomologous ω

/-- Membership of the class of `ω` in the Minkowski sum `𝒦_J^c + H_J^-`: `ω` is cohomologous to
`κ + α` with `κ` a `J`-compatible symplectic form and `α` a smooth closed `J`-anti-invariant
real two-form. -/
def InCompatiblePlusAnti (J : AlmostComplexStructure X) (ω : TwoForm X) : Prop :=
  ∃ κ α : TwoForm X, κ.IsSymplectic ∧ κ.Compatible J ∧ α.IsSmooth ∧ α.IsClosed ∧
    α.AntiInvariant J ∧ (κ.add α).Cohomologous ω

/-- Corollary 1.2, first part: `𝒦_J^t = 𝒦_J^c + H_J^-`, written as equality of the two sets of
classes, tested on closed smooth two-forms `ω` (every de Rham class has such a representative). -/
theorem reading_cor_cone_identity [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (J : AlmostComplexStructure X)
    (hJ : ∃ ω : TwoForm X, ω.IsSymplectic ∧ ω.Tames J) :
    ∀ ω : TwoForm X, ω.IsClosed → (InTamingCone J ω ↔ InCompatiblePlusAnti J ω) := sorry

/-- Corollary 1.2, last sentence, conditional on the cone equality `𝒦_J^t = 𝒦_J^c`
(which the corollary derives from `b₂⁺(X) = 1`; `b₂⁺` is not formalized, see the notes):
every `J`-taming symplectic form `ω` has a smooth `J`-compatible symplectic representative `η`
with `[η] = [ω]`. -/
theorem reading_cor_equal_cones_representative [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (J : AlmostComplexStructure X)
    (hJ : ∃ ω : TwoForm X, ω.IsSymplectic ∧ ω.Tames J)
    (hcones : ∀ ω : TwoForm X, ω.IsClosed → (InTamingCone J ω ↔ InCompatibleCone J ω)) :
    ∀ ω : TwoForm X, ω.IsSymplectic → ω.Tames J →
      ∃ η : TwoForm X, η.IsSymplectic ∧ η.Compatible J ∧ η.Cohomologous ω := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

Manifold.  "Closed connected smooth real four-manifold" = `[TopologicalSpace X]`,
`[ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]`, `[IsManifold (𝓡 4) Cinf X]` (C^∞ transition maps;
`Cinf` is `(⊤ : ℕ∞)`, i.e. C^∞, not the analytic top element), `[T2Space X]`, `[CompactSpace X]`,
`[ConnectedSpace X]`.  "Closed" = compact without boundary; no boundary is automatic because
the model with corners is `𝓡 4` (the whole of `ℝ⁴`).  Second countability is not assumed
separately (it follows from compactness).  `IsManifold` sits in the section variables, so it
is a hypothesis of every theorem (it is also needed to build Mathlib's tangent bundle).

Tangent vectors.  `TangentSpace (𝓡 4) x` is Mathlib's tangent space, which is `ℝ⁴` expressed in
the coordinates of the preferred chart `chartAt x`.  `tangentCoordChange (𝓡 4) a b p` is the
derivative of the transition map from chart `a` to chart `b` at `p`.

Smoothness of a tensor field (how it is defined).  For each point `y`, I form the local
representative in the chart at `y`: for `z` in the chart's target and `p = chart⁻¹(z)`,
vectors given in chart-`y` coordinates are converted to chart-`p` coordinates by
`tangentCoordChange y p p`, fed to the tensor at `p`, and (for `J`) the output converted back.
A field is smooth iff each local representative is `ContDiffOn ℝ Cinf` on the (open) target of the
chart at `y`.  Since the preferred charts cover `X` and transition maps are smooth, this is the
usual notion.  (I did not use Mathlib's hom-bundle `ContMDiff` sections; the chart version is
equivalent and simpler to state.)

Closedness of a two-form (how it is defined).  `dω = 0` is the chart-wise identity
`(D_u ω)(v,w) - (D_v ω)(u,w) + (D_w ω)(u,v) = 0` for all coordinate vectors `u v w` and all
points of every preferred chart's target, where `D` is `fderiv` of the local representative.
Closedness includes smoothness, so `fderiv` is never taken of a non-differentiable function
(the target is open, so `fderiv` is the true derivative there).  Because `d` commutes with the
smooth transition maps, this does not depend on the charts.

Two-forms.  "Real two-form" = field of antisymmetric continuous bilinear forms
`T_x X × T_x X → ℝ` (equivalently, alternating; over `ℝ` antisymmetric = alternating).
Symplectic = smooth, nondegenerate (`u ≠ 0 → ∃ v, ω(u,v) ≠ 0` pointwise) and closed.
Taming: `ω(v, Jv) > 0` for every nonzero `v` at every point.  Compatible: taming plus
`ω(Ju, Jv) = ω(u, v)` ("in addition" read as: compatible includes taming).

Almost complex structure: `J x` a continuous linear endomorphism of `T_x X` with `J(Jv) = -v`,
smooth as above.

Theorem 1.1: the hypothesis "tamed by a symplectic form" = there is a two-form that is
symplectic (hence smooth) and tames `J`; the conclusion: a smooth symplectic form compatible
with the given `J`.  No cohomological condition on the conclusion.

Corollary 1.2.  De Rham cohomology is not in Mathlib.  I avoid quotients: two closed smooth
two-forms have the same class iff their difference is `dβ` for a global smooth one-form `β`
(checked in every chart, `dβ(u,v) = (D_u β)(v) - (D_v β)(u)`).  The sets of classes `𝒦^t`,
`𝒦^c`, `H^-` and the Minkowski sum are encoded by membership predicates on closed smooth
representatives; the identity `𝒦^t = 𝒦^c + H^-` becomes "for every closed smooth `ω`,
`[ω] ∈ 𝒦^t ↔ [ω] ∈ 𝒦^c + H^-`".  This is equivalent to equality of subsets of `H²(X;ℝ)`
because every class has a closed smooth representative.  The hypotheses of the corollary
(those of Theorem 1.1) are kept.

What the excerpt does not pin down, and is not formalized:
- `b₂⁺(X)`, "the positive index of the intersection form", needs the cup-product / integration
  pairing on `H²(X;ℝ)` of the oriented 4-manifold (orientation induced by `J`).  The excerpt
  does not define the intersection form, and Mathlib has no integration of differential forms
  on manifolds, so the implication `b₂⁺(X) = 1 → 𝒦^t = 𝒦^c` is NOT stated.  The orientation
  induced by `J` is therefore also not formalized (it only matters for `b₂⁺`).
- Instead, `reading_cor_equal_cones_representative` states the final sentence ("In that case,
  every `J`-taming symplectic `ω` has a smooth `J`-compatible symplectic `η` with
  `[η] = [ω]`") with "that case" taken to be the cone equality `𝒦^t = 𝒦^c` as hypothesis.
  This conditional is close to immediate and carries much less content than the `b₂⁺` claim.
- Li–Zhang's cone comparison (used in the proof) is only cited, not formalized.
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/taming/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0628Z/O/taming/C/reading.lean

/-!
Blind reading of the taming-implies-compatibility result on closed four-manifolds (family
taming), written from the excerpt of the paper alone. Manifolds are Mathlib manifolds modelled
on the Euclidean space of dimension four. The claims are stated as `sorry` theorems. See the
comment block at the end for every ambiguity and choice.
-/

open scoped Manifold ContDiff

namespace ReaderC

/-- The model space of real dimension four. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Taming

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘(ℝ, E4) ∞ X]

/-- A smooth vector field V: the section x ↦ V x of the tangent bundle is a smooth map
from X to the total space of the tangent bundle. -/
def IsSmoothVectorField (V : (x : X) → TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4)).tangent ∞
    (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E4) X))

/-- A real two-form on X: at each point, a real bilinear form on the tangent space. -/
def TwoForm (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] : Type _ :=
  (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ

/-- A smooth real two-form: alternating at each point, and for all smooth vector fields V and W
the function x ↦ Ω_x(V x, W x) is smooth. Pairing with all global smooth vector fields is
equivalent to local smoothness, since bump functions give local smooth fields. -/
def IsSmoothTwoForm (Ω : TwoForm X) : Prop :=
  (∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E4) x), Ω x v w = -Ω x w v) ∧
  ∀ (V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x),
    IsSmoothVectorField V → IsSmoothVectorField W →
      ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun x => Ω x (V x) (W x))

/-- The derivative of a real function f along the vector field U at x, as a real number. -/
noncomputable def dirDeriv (f : X → ℝ) (U : (x : X) → TangentSpace 𝓘(ℝ, E4) x) (x : X) : ℝ :=
  mfderiv 𝓘(ℝ, E4) 𝓘(ℝ) f x (U x)

/-- The Cartan expression d omega (U, V, W) at x, for vector fields U, V, W, written with the
invariant formula. Derivatives of functions along vector fields are mfderiv applied to the value
of the field. Brackets are Mathlib's Lie brackets of vector fields. -/
noncomputable def dTwoForm (Ω : TwoForm X) (U V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x)
    (x : X) : ℝ :=
  dirDeriv (fun y => Ω y (V y) (W y)) U x
  - dirDeriv (fun y => Ω y (U y) (W y)) V x
  + dirDeriv (fun y => Ω y (U y) (V y)) W x
  - Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) U V x) (W x)
  + Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) U W x) (V x)
  - Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) V W x) (U x)

/-- Closed: smooth, and d omega vanishes on all triples of smooth vector fields. -/
def IsClosedTwoForm (Ω : TwoForm X) : Prop :=
  IsSmoothTwoForm Ω ∧
  ∀ (U V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x),
    IsSmoothVectorField U → IsSmoothVectorField V → IsSmoothVectorField W →
      ∀ x : X, dTwoForm Ω U V W x = 0

/-- Nondegenerate: at each point, the only vector pairing to zero with everything is zero. -/
def IsNondegenerate (Ω : TwoForm X) : Prop :=
  ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), (∀ w, Ω x v w = 0) → v = 0

/-- Symplectic: closed and nondegenerate. -/
def IsSymplectic (Ω : TwoForm X) : Prop :=
  IsClosedTwoForm Ω ∧ IsNondegenerate Ω

/-- A smooth almost complex structure: a fiberwise endomorphism J with J squared equal to minus
the identity, which is smooth as a map of the tangent bundle to itself covering the identity. -/
def IsSmoothAC (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) :
    Prop :=
  (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), J x (J x v) = -v) ∧
  ContMDiff (𝓘(ℝ, E4)).tangent (𝓘(ℝ, E4)).tangent ∞
    (fun v : TangentBundle 𝓘(ℝ, E4) X =>
      (⟨v.proj, J v.proj v.snd⟩ : TangentBundle 𝓘(ℝ, E4) X))

/-- The form omega tames J: omega(v, Jv) is positive for every nonzero tangent vector v. -/
def Tames (Ω : TwoForm X)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), v ≠ 0 → 0 < Ω x v (J x v)

/-- The form omega is compatible with J: it tames J and is J-invariant. -/
def Compatible (Ω : TwoForm X)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  Tames Ω J ∧ ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E4) x), Ω x (J x u) (J x v) = Ω x u v

/-- Theorem 1.1. A closed connected smooth real four-manifold X with a smooth almost complex
structure J tamed by a symplectic form carries a symplectic form compatible with J. -/
theorem reading_taming_thm_1_1 [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [BoundarylessManifold 𝓘(ℝ, E4) X]
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x)
    (hJ : IsSmoothAC J) (htame : ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Tames Ω J) :
    ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Compatible Ω J :=
  sorry

/-- The space of closed smooth real two-forms, with the classes map to the real vector space H
of de Rham classes. The excerpt does not define the de Rham class map; here it is a parameter. -/
abbrev ClosedForms (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold 𝓘(ℝ, E4) ∞ X] : Type _ :=
  {Ω : TwoForm X // IsClosedTwoForm Ω}

/-- The real classes K_J^t represented by J-taming symplectic forms. -/
def Kt {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ Ω : ClosedForms X, IsNondegenerate Ω.1 ∧ Tames Ω.1 J ∧ cls Ω = c}

/-- The real classes K_J^c represented by J-compatible symplectic forms. -/
def Kc {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ Ω : ClosedForms X, IsNondegenerate Ω.1 ∧ Compatible Ω.1 J ∧ cls Ω = c}

/-- The subspace H_J^-: classes represented by smooth closed real two-forms alpha with
alpha(Ju, Jv) = -alpha(u, v). The text calls it a subspace; that is not proved here. -/
def HJminus {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ α : ClosedForms X,
    (∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E4) x), α.1 x (J x u) (J x v) = -α.1 x u v) ∧
      cls α = c}

/-- The positive index of a bilinear form Q on a finite-dimensional real vector space H: the
largest dimension of a subspace on which Q is positive definite. -/
noncomputable def posIndex {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ H, Module.finrank ℝ W = k ∧ ∀ w ∈ W, w ≠ 0 → 0 < Q w w}

/-- Corollary 1.2 (taming and compatible cones), as far as the excerpt defines its terms.
Here H is a finite-dimensional real vector space of classes, cls is the class map, and Q is an
arbitrary bilinear form standing in for the intersection form. The first conjunct is the
Minkowski-sum identity K_J^t = K_J^c + H_J^-. The second conjunct says that if the positive
index of Q is one then K_J^t = K_J^c. The third says that every J-taming symplectic form has a
J-compatible symplectic representative in the same class. -/
theorem reading_taming_cor_1_2 {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [BoundarylessManifold 𝓘(ℝ, E4) X]
    (cls : ClosedForms X → H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x)
    (hJ : IsSmoothAC J) (htame : ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Tames Ω J) :
    Kt cls J = {c | ∃ a ∈ Kc cls J, ∃ b ∈ HJminus cls J, c = a + b} ∧
      (posIndex Q = 1 → Kt cls J = Kc cls J) ∧
      (posIndex Q = 1 →
        ∀ (Ω : TwoForm X) (hΩ : IsSymplectic Ω), Tames Ω J →
          ∃ η : TwoForm X, ∃ hη : IsSymplectic η, Compatible η J ∧
            cls ⟨η, hη.1⟩ = cls ⟨Ω, hΩ.1⟩) :=
  sorry

end Taming

end ReaderC

/-
AMBIGUITIES AND CHOICES (taming)

1. Manifold. X is a Mathlib manifold with a ChartedSpace over E4 = EuclideanSpace R (Fin 4),
   with the smooth structure IsManifold of model 𝓘(R, E4) at smoothness infinity. Closed is
   formalized as compact, Hausdorff (T2), and without boundary (BoundarylessManifold). Connected
   is ConnectedSpace. Dimension four is built into the model space. Orientation is not
   formalized; the corollary says the orientation is the one induced by J, which I did not
   encode (the intersection form Q is an arbitrary parameter).

2. Smooth almost complex structure. J is a fiberwise real-linear endomorphism of the tangent
   spaces with J squared equal to minus the identity, and the global map on the tangent
   bundle, v ↦ (base point of v, J applied to the fiber vector), is C-infinity from the tangent
   bundle to itself. This is the standard smoothness of a bundle endomorphism. The text says
   only "smooth almost complex structure"; this is my reading.

3. Smooth real two-form. A two-form is a fiberwise bilinear map on tangent spaces, alternating
   by an explicit clause in IsSmoothTwoForm. Smoothness: for all smooth vector fields V and W the
   function x ↦ Ω_x(V x, W x) is C-infinity. This is equivalent to smoothness in charts
   (pairing with global fields is local by bump functions). Smoothness of a vector field is
   formalized as the section being a C-infinity map from X to its tangent bundle.

4. Closed (dΩ = 0). Mathlib has no exterior derivative on manifolds. I used the invariant
   Cartan formula, which is a standard equivalent for smooth forms: for smooth fields U, V, W,
   dΩ(U,V,W) = U Ω(V,W) - V Ω(U,W) + W Ω(U,V) - Ω([U,V],W) + Ω([U,W],V) - Ω([V,W],U).
   Derivatives of functions are mfderiv applied to the field, and brackets are Mathlib's
   mlieBracket. The closedness condition is stated for all smooth fields and smoothness is
   included in IsClosedTwoForm, so the mfderiv and mlieBracket junk values (0 for
   non-differentiable functions and for non-smooth fields) cannot make a non-smooth form closed.

5. Symplectic. Closed and nondegenerate, where nondegenerate means: for each x, a tangent vector
   with Ω_x(v, w) = 0 for all w is zero. Taming forces nondegeneracy, as the text says.

6. Taming and compatible. Taming: Ω(v, Jv) > 0 for every nonzero tangent vector v (the text
   says "for every nonzero tangent vector v"). Compatible: taming, plus Ω(Ju, Jv) = Ω(u, v).
   The text says "compatible with J if, in addition, Ω(Ju,Jv) = Ω(u,v)"; I read "in addition"
   as "taming and invariant". Compatible is used for the form in the conclusion, which is
   required to be symplectic.

7. Theorem 1.1. "Suppose J is tamed by a symplectic form" is a hypothesis of the form
   ∃ Ω symplectic and taming J. The conclusion is ∃ symplectic Ω compatible with J. The text
   says "there is a smooth symplectic form compatible with J", so smoothness is inside
   IsSymplectic.

8. Corollary 1.2, terms not defined in the excerpt. The excerpt uses (a) de Rham classes in
   H^2(X; R) (not defined here; the class map cls is a parameter, from closed smooth forms
   to a finite-dimensional real vector space H, and I did not require that cls is the de Rham
   map, that it kills exact forms, or that it is injective on cohomology), (b) the intersection
   form and its positive index b_2^+ (the excerpt does not define the intersection form; Q is
   an arbitrary bilinear form on H, and posIndex is the largest dimension of a subspace on which
   Q is positive definite; the orientation induced by J is not encoded), and (c) the Minkowski
   sum, which I wrote as the set of sums a + b with a in K_J^c and b in H_J^-.
   The excerpt does not say H is finite-dimensional; I added FiniteDimensional, which is needed
   for posIndex to be a genuine maximum rather than junk. This is an extra assumption, not
   from the excerpt.

9. posIndex junk. posIndex is sSup of a set of naturals. With FiniteDimensional H the set is
   bounded by the finite dimension and nonempty (it contains 0, from the zero subspace), so sSup
   gives the genuine maximum and no junk value arises.

10. H_J^- is called a subspace by the text. This is not proved in the formal statement; it is a
    set of classes as defined. The corollary's Minkowski identity is stated for these sets.

11. The third conjunct of the corollary. The text says: when b_2^+ = 1 every J-taming
    symplectic form has a smooth J-compatible symplectic representative with the same class in
    H^2(X; R). I used the class map cls for equality of classes. The text's "smooth" is included
    in IsSymplectic.

12. Hypothesis of the corollary. The text's corollary is about X, J satisfying the hypotheses of
    Theorem 1.1. I included hJ and htame as hypotheses of the corollary. The theorem's conclusion
    (Kc nonempty) is not stated separately; the corollary's first conjunct does not need it.
-/
