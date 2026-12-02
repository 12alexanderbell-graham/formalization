import Mathlib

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
