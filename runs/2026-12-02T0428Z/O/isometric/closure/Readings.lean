import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of isometric, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/isometric/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0428Z/O/isometric/B/reading.lean

namespace ReaderB

open scoped ContDiff

/-- The plane `ℝ²` with Euclidean structure (coordinates `x 0, x 1`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The open square `(-1,1)²`. -/
def Square : Set Plane := {x | ∀ i, |x i| < 1}

/-- A smooth positive definite Riemannian metric on `(-1,1)²`, given by its coefficient functions
`g i j` (symmetric, `C^∞` on the square, positive definite at every point). -/
def IsSmoothPosDefMetric (g : Fin 2 → Fin 2 → Plane → ℝ) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (g i j) Square) ∧
  (∀ i j, ∀ x ∈ Square, g i j x = g j i x) ∧
  (∀ x ∈ Square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, g i j x * v i * v j)

/-- Coordinate vector `e_i` of the plane. -/
noncomputable def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- `F : U → ℝ³` is a `C^∞` isometric immersion of `(U, g)`: `F` is `C^∞` on the open set `U`,
`⟨∂_i F, ∂_j F⟩ = g_ij` on `U`, and `dF` is injective at each point. -/
def IsIsometricImmersion (g : Fin 2 → Fin 2 → Plane → ℝ) (U : Set Plane) (F : Plane → Space3) :
    Prop :=
  ContDiffOn ℝ ∞ F U ∧
  (∀ x ∈ U, ∀ i j, inner ℝ (fderiv ℝ F x (e i)) (fderiv ℝ F x (e j)) = g i j x) ∧
  (∀ x ∈ U, Function.Injective (fderiv ℝ F x))

/-- A smooth isometric embedding: an isometric immersion that is a topological embedding of `U`. -/
def IsIsometricEmbedding (g : Fin 2 → Fin 2 → Plane → ℝ) (U : Set Plane) (F : Plane → Space3) :
    Prop :=
  IsIsometricImmersion g U F ∧ Topology.IsEmbedding (fun x : U => F x)

/-- Theorem A, both sentences. -/
theorem readingTheoremA :
    ∃ g : Fin 2 → Fin 2 → Plane → ℝ, IsSmoothPosDefMetric g ∧
      (∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → U ⊆ Square →
        ¬ ∃ F : Plane → Space3, IsIsometricImmersion g U F) ∧
      (∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → U ⊆ Square →
        ¬ ∃ F : Plane → Space3, IsIsometricEmbedding g U F) := sorry

/-!
Ambiguities and choices.

* The metric is a 2x2 array of real functions `g i j` on the plane, only meaningful on the square; no
  matrix norm is needed. Smoothness is `ContDiffOn ℝ ∞` on the open square (`∞` is `C^∞`, not analytic).
  Symmetry and positive definiteness are required on the square; positive definiteness is
  `0 < ∑ g_ij v_i v_j` for all nonzero `v : Fin 2 → ℝ`.
* "Open neighborhood U of the origin" for a metric living on the square: `U` is open, contains `0`
  and is contained in the square (the metric is not defined elsewhere).
* A map `F : U → ℝ³` is written as a total function `Plane → Space3` that is `C^∞` on `U`; values outside
  `U` are irrelevant. `fderiv` is used only on the open set `U` where `F` is differentiable, so no
  junk 0 derivative is used. The partial derivatives are `fderiv ℝ F x (e i)`.
* Isometric: `inner ℝ (∂_i F) (∂_j F) = g_ij` on all of `U`. The text notes rank 2 follows; the
  injectivity of `dF` is nevertheless included explicitly so the definition says "immersion" literally
  (it is implied, so it makes the nonexistence claim no weaker).
* Embedding: immersion plus `Topology.IsEmbedding` of the restriction `F|_U` (topological embedding).
  The second sentence of Theorem A is stated as a separate conjunct (it is a consequence of the first).
* The Taylor-jet remark (Cor. flat-jet) is not part of Theorem A and is not formalized.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0428Z/O/isometric/C/reading.lean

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
