import Mathlib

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
