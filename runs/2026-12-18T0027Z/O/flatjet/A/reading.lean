import Mathlib

/-!
# Blind reading A: the flat-jet corollary (target O, O83)

A smooth positive definite metric on the open square `(-1,1)^2`, in the fixed coordinates
`X, Y`, with no smooth isometric immersion (nor embedding) of any open neighbourhood of the
origin into Euclidean three-space, and with the Euclidean Taylor jet at the origin.
-/

open scoped ContDiff

namespace ReaderA

/-- The open square `(-1,1)^2`, with coordinates `p.1 = X`, `p.2 = Y`. -/
def square : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/-- The coordinate vectors: `coordVec 0 = ∂_X = (1,0)`, `coordVec 1 = ∂_Y = (0,1)`. -/
def coordVec : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- Kronecker delta `δ_ij`, the Euclidean metric in the coordinates `X, Y`. -/
def kron (i j : Fin 2) : ℝ := if i = j then 1 else 0

/-- A `C^∞` positive definite Riemannian metric on `(-1,1)^2`, given by its components
`g i j : ℝ × ℝ → ℝ` in the fixed coordinates `X, Y`. Values outside the square are irrelevant:
every field below, and every statement using a metric, only looks at points of the square
(or at germs at points of the open square). -/
structure SmoothMetric where
  g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (g i j) square
  symm : ∀ i j, ∀ p ∈ square, g i j p = g j i p
  posDef : ∀ p ∈ square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * g i j p

/-- The coordinate partial derivative `∂_i F (p) = dF_p (e_i)`. -/
noncomputable def partialCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (i : Fin 2) (p : ℝ × ℝ) : E :=
  fderiv ℝ F p (coordVec i)

/-- `F : U → ℝ^3` is a `C^∞` isometric immersion of the open neighbourhood `U` of the origin,
`U ⊆ (-1,1)^2`, for the metric `g`: `F` is `C^∞` on `U`, `⟨∂_i F, ∂_j F⟩ = g_ij` on `U`, and
`dF` has rank two (is injective) at every point of `U`. -/
def IsSmoothIsometricImmersion (g : SmoothMetric) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧ U ⊆ square ∧
  ContDiffOn ℝ ∞ F U ∧
  (∀ p ∈ U, ∀ i j, inner ℝ (partialCoord F i p) (partialCoord F j p) = g.g i j p) ∧
  (∀ p ∈ U, Function.Injective (fderiv ℝ F p))

/-- A `C^∞` isometric embedding: an isometric immersion which is moreover a topological
embedding of `U` into `ℝ^3`. -/
def IsSmoothIsometricEmbedding (g : SmoothMetric) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSmoothIsometricImmersion g U F ∧ Topology.IsEmbedding (U.domRestrict F)

/-- The partial derivative `∂^α f (p) = ∂_X^{α 0} ∂_Y^{α 1} f (p)` for a multi-index
`α : Fin 2 → ℕ` (an element of `ℕ_0^2`): the `(α 0 + α 1)`-th Fréchet derivative of `f` at `p`
applied to `α 0` copies of `∂_X` followed by `α 1` copies of `∂_Y`. -/
noncomputable def partialAlpha (α : Fin 2 → ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (α 0 + α 1) f p
    (fun k => if (k : ℕ) < α 0 then coordVec 0 else coordVec 1)

/-- Corollary `cor:flat-jet` together with everything Theorem A states: there is a `C^∞`
positive definite metric on `(-1,1)^2` such that no open neighbourhood `U` of the origin admits
a `C^∞` isometric immersion into `ℝ^3` (in particular no `C^∞` isometric embedding), and
`∂^α (g_ij - δ_ij)(0) = 0` for every multi-index `α ∈ ℕ_0^2` and all `i, j`. -/
theorem reading_flatJet :
    ∃ g : SmoothMetric,
      (∀ (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
        ¬ IsSmoothIsometricImmersion g U F) ∧
      (∀ (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
        ¬ IsSmoothIsometricEmbedding g U F) ∧
      (∀ (α : Fin 2 → ℕ) (i j : Fin 2),
        partialAlpha α (fun p => g.g i j p - kron i j) 0 = 0) := sorry

end ReaderA

/-
Reading notes (reader A).

Objects.
* The surface is the open square `(-1,1)^2 ⊆ ℝ × ℝ`, with `X = p.1`, `Y = p.2`. A metric is
  its component matrix `g i j : ℝ × ℝ → ℝ` (indices `Fin 2`, `0 ↔ 1` of the text, `1 ↔ 2`),
  required `C^∞` on the open square (`ContDiffOn ℝ ∞`, with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`,
  i.e. smooth, NOT `ω`/analytic), symmetric and positive definite at every point of the square.
  Values of `g` off the square are junk and never used: every condition is restricted to the
  square, and the jet condition is about the germ at `0`, an interior point.
* `ℝ^3` is `EuclideanSpace ℝ (Fin 3)` with its standard inner product `inner ℝ`.
* `∂_i F (p)` is `fderiv ℝ F p (e_i)`.

Choices and ambiguities.
1. "open neighborhood U of the origin": `U` open in `ℝ × ℝ`, `0 ∈ U`, `U ⊆ (-1,1)^2` (U is a
   neighbourhood in the surface `(-1,1)^2`, where the metric lives). No connectedness asked.
2. "C^∞ isometric immersion": `F` is `C^∞` on `U` and `⟨∂_i F, ∂_j F⟩ = g_ij` on `U` for all
   `i, j`. The text says positive definiteness of `g` forces `rank dF = 2`; I state the
   immersion condition explicitly anyway (`fderiv ℝ F p` injective on `U`). Because of positive
   definiteness this conjunct is implied by the others, so including it does not change the
   claim.
3. "In particular, no such neighborhood admits a smooth isometric embedding": included as a
   separate conjunct, with embedding = isometric immersion that is a topological embedding of
   `U` (`Topology.IsEmbedding (U.domRestrict F)`). It follows from the immersion conjunct, so it
   only makes the statement literal.
4. `∂^α` for `α ∈ ℕ_0^2`: `α : Fin 2 → ℕ`, `α 0` = order in `X`, `α 1` = order in `Y`;
   `∂^α f (0) = D^{α 0 + α 1} f (0) (e_X, …, e_X, e_Y, …, e_Y)` via `iteratedFDeriv`. For a
   function `C^∞` near `0` the iterated derivative is symmetric, so the order of the
   directions (and hence the convention `∂_X^a ∂_Y^b` vs `∂_Y^b ∂_X^a`) is immaterial; the
   multi-index `α = 0` gives the zeroth-order condition `g_ij(0) = δ_ij`.
5. "The metric in Theorem A can be chosen so that ...": read as one existential: some metric
   has both Theorem A's property and the flat jet.

Junk values.
* `fderiv` / `iteratedFDeriv` of a non-differentiable function is `0` in Mathlib. The jet
  condition is applied to `g_ij - δ_ij`, which is `C^∞` on the open square (the structure field
  `smooth`), and `0` is an interior point, so `iteratedFDeriv` at `0` is the genuine derivative;
  a statement "all jets vanish" could otherwise be satisfied vacuously by a non-smooth `g`, which
  the `smooth` field excludes. In the immersion, `fderiv ℝ F p` is used only for `p ∈ U` with
  `U` open and `F` `C^∞` on `U`, so it is the genuine differential; a non-differentiable `F`
  is not an immersion by hypothesis (`ContDiffOn`), so the negative statement cannot be won by
  junk derivatives either.
* No natural-number subtraction (only `α 0 + α 1` and `k < α 0`) and no division appear.

The abstract's first sentence.
"A smooth positive-definite Riemannian metric on `(-1,1)^2` that agrees with the Euclidean metric
to every order at the origin, yet no neighborhood of the origin admits a smooth isometric
immersion into Euclidean three-space." I read this as the same claim as the corollary, so no
second theorem: (a) "agrees to every order at the origin" for a smooth metric means the same full
Taylor jet, i.e. all partials of `g_ij - δ_ij` vanish at `0` (equivalently `g_ij - δ_ij = O(|p|^k)`
for every `k`, by Taylor's theorem); (b) "no neighborhood" vs "no open neighborhood": every
neighbourhood contains an open one and an isometric immersion restricts to one on it, so the
two non-existence statements are equivalent.
-/
