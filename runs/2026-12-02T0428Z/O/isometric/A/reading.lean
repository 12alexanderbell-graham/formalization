import Mathlib

/-!
# Blind reading A of O83: a smooth metric with no local isometric immersion into three-space

Smooth positive definite metrics on the open square `(-1,1)²`, smooth isometric immersions
(and embeddings) of an open neighbourhood `U` of the origin into `ℝ³`, and Theorem A.
-/

open scoped ContDiff InnerProductSpace

namespace ReaderA

/-- The open square `(-1,1)²`. -/
def square : Set (ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1

/-- The coordinate vectors `e₁ = (1,0)`, `e₂ = (0,1)` of `ℝ²` (indexed by `Fin 2`). -/
def coordVec : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- A `C^∞` positive definite Riemannian metric on `(-1,1)²`, given in the global coordinates by
its coefficient matrix `g p = (g_ij(p))`: each coefficient is `C^∞` on the square and the
matrix is symmetric positive definite at each point of the square. -/
def IsSmoothMetric (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p => g p i j) square) ∧
    ∀ p ∈ square, (g p).PosDef

/-- An open neighbourhood `U` of the origin in `(-1,1)²`. -/
def IsOriginNbhd (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ((0, 0) : ℝ × ℝ) ∈ U ∧ U ⊆ square

/-- The partial derivative `∂_i F (p) = dF_p(e_i)`. -/
noncomputable def partialDeriv (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 2)
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ F p (coordVec i)

/-- A `C^∞` isometric immersion `F : (U, g) → ℝ³`: `F` is `C^∞` on `U`, its differential is
injective at every point of `U`, and `⟨∂_i F, ∂_j F⟩ = g_ij` on `U` for `i, j ∈ {1, 2}`. -/
def IsSmoothIsometricImmersion (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ ∞ F U ∧
    (∀ p ∈ U, Function.Injective (fderiv ℝ F p)) ∧
    ∀ p ∈ U, ∀ i j : Fin 2, ⟪partialDeriv F i p, partialDeriv F j p⟫_ℝ = g p i j

/-- A `C^∞` isometric embedding: an isometric immersion that is a topological embedding of `U`
(homeomorphism onto its image). -/
def IsSmoothIsometricEmbedding (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSmoothIsometricImmersion g U F ∧ Topology.IsEmbedding (U.domRestrict F)

/-- Theorem A (both sentences, for the same metric `g`). -/
theorem reading_theoremA :
    ∃ g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsSmoothMetric g ∧
      (∀ U : Set (ℝ × ℝ), IsOriginNbhd U →
        ¬ ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsSmoothIsometricImmersion g U F) ∧
      (∀ U : Set (ℝ × ℝ), IsOriginNbhd U →
        ¬ ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsSmoothIsometricEmbedding g U F) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. The surface is the coordinate domain `(-1,1)²` itself, so the metric is a single matrix-valued
   function `g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ` in the standard coordinates. Its values off
   the square are irrelevant (all conditions are imposed only on the square or on `U ⊆ square`).
2. "C^∞" is `ContDiffOn ℝ ∞` with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)` (smooth, not analytic `ω`).
   Smoothness of `g` is smoothness of each coefficient `g_ij` on the (open) square.
3. "Positive definite Riemannian metric": `Matrix.PosDef (g p)` at every `p` in the square,
   which over `ℝ` includes symmetry `g_ij = g_ji` (Hermitian = symmetric).
4. "Open neighborhood U of the origin": open in `ℝ²`, contains `(0,0)`, contained in the square
   (the metric is only defined there). The topology on `ℝ × ℝ` is the product topology, which is
   the Euclidean one; no norm on the domain is used in the statement.
5. Partial derivatives `∂_i F = dF(e_i)` via `fderiv`. Since `U` is open and `F` is `C^∞` on
   `U`, `F` is differentiable at every point of `U`, so `fderiv` is never the junk value `0`
   at points where it is used. `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with its standard inner
   product `⟪·,·⟫_ℝ`.
6. "Isometric immersion": besides the equations `⟨∂_iF, ∂_jF⟩ = g_ij` I include injectivity of
   `dF` (the definition of an immersion). The text notes positive definiteness already forces
   `rank dF = 2`, so this conjunct is redundant and does not change the content; it only makes
   the nonexistence claim formally about the literal notion.
7. `F` is a function on all of `ℝ × ℝ`; only its restriction to `U` matters (`ContDiffOn` and
   all equations are on `U`, and `fderiv` at `p ∈ U` depends only on `F` near `p` in the open
   set `U`). This is equivalent to `F` being defined on `U` only.
8. Second sentence ("no such neighborhood admits a smooth isometric embedding"): embedding =
   isometric immersion that is a topological embedding of `U` into `ℝ³`
   (`Topology.IsEmbedding (U.domRestrict F)`). Stated for the same `g` as the first sentence. It is
   a formal consequence of the first.
9. The flat-jet refinement (same full Taylor jet as the Euclidean metric at the origin) is a
   later corollary, not part of Theorem A as stated, and is not formalized.
-/
