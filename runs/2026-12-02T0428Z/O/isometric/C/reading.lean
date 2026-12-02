import Mathlib

/-!
# Reading C of O83: a smooth metric with no local isometric immersion into three-space

Source: isometric/sources/excerpts.tex (abstract, introduction, and Theorem A with its
two sentences).
-/

open Set

noncomputable section

namespace ReaderC

/-- The open square (-1,1)^2 in the plane R × R. -/
def square : Set (ℝ × ℝ) :=
  Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

/-- The origin (0,0). -/
def origin : ℝ × ℝ := (0, 0)

/-- The coordinate tangent vectors e_1 = (1,0), e_2 = (0,1) of R × R, indexed by Fin 2. -/
def basis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- A smooth positive definite Riemannian metric on (-1,1)^2, given in coordinates by a
symmetric 2×2 real matrix g p at each point p of the square. The entries are C^∞ on the
open square (ℕ∞ ⊤ is the infinite order of smoothness) and g p is positive definite. -/
def IsSmoothPosDefMetric (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ p ∈ square, ∀ i j : Fin 2, g p i j = g p j i) ∧
  (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g p i j) square) ∧
  (∀ p ∈ square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (Matrix.mulVec (g p) v))

/-- A smooth isometric immersion F of (U, g) into R^3, where U is an open neighbourhood
of the origin contained in the square, F is C^∞ on U, and the pullback of the Euclidean
metric of R^3 is g on U: ⟨∂_i F, ∂_j F⟩ = g_ij. Partial derivatives are the Fréchet
derivatives of F in the coordinate directions. F is C^∞ on the open set U, so these
derivatives are the genuine ones and no junk value of fderiv is used. -/
def IsSmoothIsometricImmersion (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → (Fin 3 → ℝ)) : Prop :=
  IsOpen U ∧ origin ∈ U ∧ U ⊆ square ∧
  ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
  ∀ p ∈ U, ∀ i j : Fin 2,
    dotProduct (fderiv ℝ F p (basis i)) (fderiv ℝ F p (basis j)) = g p i j

/-- A smooth isometric embedding: a smooth isometric immersion that is also a topological
embedding of U (injective, homeomorphism onto its image), restricted to U. -/
def IsSmoothIsometricEmbedding (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → (Fin 3 → ℝ)) : Prop :=
  IsSmoothIsometricImmersion g U F ∧ Topology.IsEmbedding (U.domRestrict F)

/-- Theorem A, both sentences. There is a smooth positive definite metric g on (-1,1)^2
such that no open neighbourhood U of the origin admits a smooth isometric immersion of
(U, g) into R^3; and, in particular, no such neighbourhood admits a smooth isometric
embedding. -/
theorem reading_theorem_A :
    ∃ g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsSmoothPosDefMetric g ∧
      (¬ ∃ U : Set (ℝ × ℝ), ∃ F : ℝ × ℝ → (Fin 3 → ℝ), IsSmoothIsometricImmersion g U F) ∧
      (¬ ∃ U : Set (ℝ × ℝ), ∃ F : ℝ × ℝ → (Fin 3 → ℝ), IsSmoothIsometricEmbedding g U F) := by
  sorry

end ReaderC

end

/-
## Comment block: ambiguities and choices

1. Domain: (-1,1)^2 is `square`, the product of open intervals in ℝ × ℝ. The metric
   is defined and positive definite on the square, and the immersion domains U are
   open subsets of the square containing the origin (the text's "neighbourhood U of
   the origin" in (-1,1)^2; the text's (U, g) uses the restriction of g to U).
2. Metric: a Riemannian metric on the square is a symmetric 2×2 real matrix field g p,
   with entries C^∞ on the open square and positive definite at each point. Symmetry
   is stated pointwise; positivity is ⟨v, g p v⟩ > 0 for every nonzero real v. The
   text's "smooth positive definite Riemannian metric" is this.
3. Smoothness is ContDiffOn with (⊤ : ℕ∞), the usual C^∞ (not analytic).
4. Immersion: F : ℝ × ℝ → R^3 (as Fin 3 → ℝ with the Euclidean dot product), C^∞ on
   the open set U. The condition ⟨∂_i F, ∂_j F⟩ = g_ij is the text's displayed
   equation at each point of U. The text remarks that positive definiteness forces
   rank dF = 2; we do not add an immersion condition, since it follows from the
   equation. Coordinate vectors ∂_i are fderiv ℝ F p applied to basis i, with
   basis = (1,0), (0,1). Since F is C^∞ on the open set U, fderiv is the true derivative.
5. Embedding: the text says a smooth isometric immersion is an embedding after
   restriction to a sufficiently small neighbourhood; the second sentence of Theorem A
   is "no such neighbourhood admits a smooth isometric embedding". We encode an
   embedding as `Topology.IsEmbedding (U.domRestrict F)`, i.e. injective and a homeomorphism
   onto its image, with the U-subtype topology. So IsSmoothIsometricEmbedding includes
   the immersion conditions.
6. Quantifiers: the first sentence is "there is g such that no U and no F exists",
   so g is chosen first and the negations are over all open U and all F. The second
   sentence is also a negation over all U and F. Both conjuncts are stated, as the text says
   "in particular", but the second is a consequence of the first. We keep both.
7. Where the text says "the metric can be chosen to have the same full Taylor jet at the
   origin as the Euclidean metric" (Corollary flat-jet, not in our excerpt), we do not
   encode it. It is outside Theorem A.
8. "No completeness or topological assumption" means no completeness is required of
   U or g; our encoding puts no such condition on U beyond open and containing the origin.
9. Junk values avoided: fderiv is only evaluated at points of the open set U where F is
   C^∞, so it is the true derivative; Matrix entries are real, no division.
-/
