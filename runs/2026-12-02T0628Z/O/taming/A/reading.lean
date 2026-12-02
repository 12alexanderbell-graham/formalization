import Mathlib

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
