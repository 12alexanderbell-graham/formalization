import Mathlib

/-!
# Reader A: smooth isometric immersions of closed surfaces into four-space (O69), blind reading

Theorem 1.1: every closed smooth Riemannian surface `(M, g)` admits a `C^∞` isometric immersion
into `(ℝ⁴, δ₄)`. A closed smooth surface is a compact Hausdorff topological space with a smooth
(`C^∞`) atlas modelled on `ℝ²` without boundary; it need not be orientable or connected. The
metric is a Mathlib `ContMDiffRiemannianMetric` of class `C^∞` on the tangent bundle. The
Euclidean four-space is `EuclideanSpace ℝ (Fin 4)`, whose inner product is `δ₄`.
-/

namespace ReaderA

open scoped Manifold ContDiff
open Bundle

/-- The model plane `ℝ²` and Euclidean four-space `(ℝ⁴, δ₄)`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A smooth positive definite metric `g` on the closed surface `M`: a smoothly varying
symmetric positive definite bilinear form on each tangent space `T_pM`. -/
abbrev SmoothMetric (M : Type) [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun x : M => TangentSpace (𝓡 2) x)

/-- `F : M → ℝ⁴` is a `C^∞` isometric immersion of `(M,g)` into `(ℝ⁴, δ₄)`: `F` is smooth and
`⟨dF_p(v), dF_p(w)⟩ = g_p(v,w)` for all `p ∈ M`, `v, w ∈ T_pM`. -/
def IsSmoothIsometricImmersion {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] (g : SmoothMetric M) (F : M → E4) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ F ∧
  ∀ (p : M) (v w : TangentSpace (𝓡 2) p),
    inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E4) F p v : E4) (mfderiv (𝓡 2) 𝓘(ℝ, E4) F p w : E4)
      = g.inner p v w

/-- Theorem 1.1. -/
theorem reading_theorem_1_1
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    (g : SmoothMetric M) :
    ∃ F : M → E4, IsSmoothIsometricImmersion g F := sorry

/-- Sanity remark of the text, as a reading check: an isometric immersion has injective
differential at every point (positive definiteness). -/
theorem reading_injective_differential
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    (g : SmoothMetric M) (F : M → E4) (hF : IsSmoothIsometricImmersion g F) (p : M) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) F p) := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES

1. Closed smooth surface: "a compact smooth two-dimensional manifold without boundary", not
   assumed orientable or connected. Encoded as `[TopologicalSpace M] [T2Space M]
   [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]`.
   The model `𝓡 2` is the boundaryless model on ℝ², so "without boundary" is built in.
   Hausdorff (`T2Space`) is added as part of the usual meaning of "manifold"; second
   countability follows from compactness plus local Euclideanity, so it is not added.
   No orientability, connectedness or nonemptiness hypothesis is imposed (the empty surface
   makes the statement vacuous, harmlessly). `M : Type` (universe 0) is a mild restriction.

2. Smoothness: `∞` is `C^∞` (`((⊤ : ℕ∞) : WithTop ℕ∞)`), not analytic `ω`; both for the
   atlas, for the metric and for `F`.

3. Smooth Riemannian metric: Mathlib's `ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (TangentSpace)`,
   a family `g.inner p : T_pM →L T_pM →L ℝ`, symmetric, positive definite, `C^∞` as a section
   of the bundle of bilinear forms. It also carries a field `isVonNBounded` (the unit ball of
   `g_p` is bounded), which is automatic in finite dimension, so it adds no restriction.

4. Isometric immersion: a `C^∞` map `F : M → ℝ⁴` (`ContMDiff ... ∞`) with
   `⟨dF_p v, dF_p w⟩ = g_p(v,w)` for all `p, v, w`, the inner product being that of
   `EuclideanSpace ℝ (Fin 4)`, i.e. `δ₄ = Σ dx_i²`. `dF_p` is `mfderiv`; since `F` is required
   smooth, `mfderiv` is the genuine differential (no junk zero). Immersion (injective `dF_p`)
   is not stated as a separate requirement because the text says it follows from the
   isometry condition and positive definiteness; this consequence is recorded as the separate
   check `reading_injective_differential`. Self-intersections are allowed (no injectivity of
   `F`).

5. `(ℝ⁴, δ₄)`: `EuclideanSpace ℝ (Fin 4)` with its standard model `𝓘(ℝ, E4)`; its tangent
   spaces are identified with `E4` itself, so the inner product of differentials is
   `δ₄`.

6. No junk values: no division, subtraction, sup/inf, logs or integrals appear.
-/
