import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of immersion, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-11-27T1828Z/O/immersion/A/reading.lean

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

-- ===== reader B: runs/2026-11-27T1828Z/O/immersion/B/reading.lean

open scoped Manifold ContDiff
open Bundle

namespace ReaderB

/-- Euclidean four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Euclidean plane, the model space of a surface. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Theorem 1.1: every closed smooth surface (compact, Hausdorff, smooth 2-manifold without
boundary; not assumed orientable or connected) with a smooth positive definite metric `g` admits a
`C^∞` map `F : M → ℝ⁴` with `⟨dF_p v, dF_p w⟩ = g_p(v,w)`. -/
theorem readingImmersion
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun x : M => TangentSpace (𝓡 2) x)) :
    ∃ F : M → E4, ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ F ∧
      ∀ (p : M) (v w : TangentSpace (𝓡 2) p),
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E4) F p v) (mfderiv (𝓡 2) 𝓘(ℝ, E4) F p w)
          = g.inner p v w := sorry

end ReaderB

/-!
Ambiguities and choices.

* Surface: `M : Type` with `T2Space`, `CompactSpace`, a charted space over `EuclideanSpace ℝ (Fin 2)`
  and `IsManifold (𝓡 2) ∞ M`. `𝓡 2` is the model with corners with no boundary, so M is closed.
  No connectedness, orientability or second countability hypothesis (second countability follows
  from compact, Hausdorff and locally Euclidean). The empty surface is allowed; the claim is then
  trivial. Dimension is fixed to 2 by the model space.
* Smoothness class: `∞` is the extended-natural smooth class, not analytic (`ω`).
* Metric: Mathlib's `ContMDiffRiemannianMetric` of class `∞` on the tangent bundle: a smooth family
  of continuous symmetric positive definite bilinear forms `g.inner p`. Mathlib's structure also
  contains a von Neumann boundedness field; it holds automatically in finite dimension, so this
  costs nothing. The metric is passed as data `g`; I do not use it as a typeclass.
* Immersion condition: stated only as the isometry equation, as in the text (injectivity of dF
  follows from positive definiteness). `mfderiv` is the derivative of `F`; since `F` is smooth,
  it is differentiable at every point, so there is no junk `0` derivative. `TangentSpace 𝓘(ℝ,E4) (F p)`
  is definitionally `E4`, and `inner ℝ` is the Euclidean inner product, so the target metric is
  the standard one (delta_4).
* Tangent vectors v w range over `TangentSpace (𝓡 2) p`, which is defeq to `E2`.
* Universe: M is in `Type` (universe 0); no loss for a statement about a single surface.
* No junk values: no division, no subtraction, no sSup, no integrals.
-/

-- ===== reader C: runs/2026-11-27T1828Z/O/immersion/C/reading.lean

/-!
Blind reading of target O, item O69: every closed smooth Riemannian surface admits a
C-infinity isometric immersion into Euclidean four-space. Mathlib's manifold and
smooth Riemannian metric notions are used; the claim is `sorry`.
-/

open Manifold ContDiff

namespace ReaderC

noncomputable section

/-- Theorem 1.1 of the excerpt. M is a closed (compact, Hausdorff, without boundary)
smooth surface: a smooth 2-dimensional manifold with the model R^2 and no boundary.
M need not be connected or orientable. g is a smooth Riemannian metric (a smooth,
fibrewise positive definite inner product on the tangent spaces). The claim: there is a
smooth map F : M -> R^4 whose differential preserves the metric, i.e. the pullback of the
Euclidean inner product on R^4 equals g. -/
theorem reading_thm_1_1
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)) :
    ∃ F : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 2) (𝓡 4) ∞ F ∧
      ∀ (p : M) (v w : TangentSpace (𝓡 2) p),
        @inner ℝ (EuclideanSpace ℝ (Fin 4)) _
            (mfderiv (𝓡 2) (𝓡 4) F p v) (mfderiv (𝓡 2) (𝓡 4) F p w) = g.inner p v w := by
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O69):

1. Closed surface: a compact Hausdorff smooth 2-manifold with no boundary. The model is
   EuclideanSpace ℝ (Fin 2) with the identity model 𝓡 2, so the charts carry no boundary.
   CompactSpace and T2Space together give "closed" (compact without boundary); no
   connectedness or orientability assumption is made, as the text says.
2. Smoothness of M: IsManifold (𝓡 2) ∞ M, i.e. C-infinity transition maps.
3. Smooth Riemannian metric: Mathlib's Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ on the
   tangent bundle, which carries a bilinear form inner b : T_bM ->L T_bM ->L R, symmetric,
   positive on nonzero vectors, with the von Neumann boundedness field, and C-infinity in the
   bundle sense. This is Mathlib's notion of smooth Riemannian metric; I did not write my own
   chart-coordinate version.
4. Isometric immersion: F is C-infinity as a map of manifolds (ContMDiff with model 𝓡 2 to 𝓡 4)
   and its differential preserves the metric: for all p and all tangent vectors v, w at p,
   <dF_p v, dF_p w> = g_p(v, w), where the inner product is the standard Euclidean one on
   R^4 (EuclideanSpace ℝ (Fin 4)), i.e. delta_4 = sum of dx_i^2. Immersion (injective
   differential) follows from positive definiteness and is not stated separately.
5. The tangent space at p in the model 𝓡 2 is definitionally EuclideanSpace ℝ (Fin 2), and
   mfderiv lands in the tangent space of R^4 at F p, which is definitionally
   EuclideanSpace ℝ (Fin 4); the inner product on that type is the Euclidean one.
6. No value-level junk: mfderiv of a non-differentiable map would be 0 by convention, but F
   is required to be ContMDiff, so the differential is the true one. The statement has no
   division, sSup, log, rpow, or integral.
7. The "C-infinity" immersion is ContMDiff ∞; Mathlib's ∞ is the ℕ∞ smoothness index,
   consistent with the text's C^∞.
-/
