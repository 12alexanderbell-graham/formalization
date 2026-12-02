import Mathlib

/-!
# Reader C, target O, O121: the affine Bernstein theorem in dimensions three through nine

Written from the excerpt of the source only (abstract, the setup of `Ω`, `u`,
`U^{ij}`, `w` and the affine maximal equation, the theorem and its "in particular"
sentence). Mathlib is used for the objects (derivatives, matrices, `Filter`),
and every definition below is written from the text.
-/

open Filter Topology
open scoped ContDiff

namespace ReaderC

noncomputable section

/-- The ambient space `ℝⁿ` with its Euclidean structure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-!
Choices on the setting.

* Smoothness: `ContDiffOn ℝ ∞ u Ω` (the `∞` is `⊤ : ℕ∞`, that is `C^∞`, and
  not `ω`, which is real analyticity). The text says `C^∞(Ω)`.
* `u` is a function on all of `ℝⁿ`, and only its restriction to the open set `Ω`
  is constrained. Every derivative used is taken at points of `Ω`, where it depends
  only on the values of `u` near the point, since `Ω` is open. So the values of `u`
  outside `Ω` are irrelevant. This avoids partial functions.
* Hessian: `hess u x i j = ∂ᵢ∂ⱼ u (x)`, the second Fréchet derivative
  `iteratedFDeriv ℝ 2 u x` evaluated on the coordinate vectors `eᵢ, eⱼ`. Symmetric
  by Schwarz.
* Positive definite: `Matrix.PosDef` (real symmetric, and `vᵀ H v > 0` for `v ≠ 0`).
  Then `det H > 0`, so the real power in `w` is of a positive number and `H⁻¹`
  is the actual inverse (no junk from non-invertible matrices).
* `U^{ij} = det(D²u) (D²u)⁻¹_{ij}`, the adjugate (cofactor transpose) written as
  `det • inverse`. It is well defined because `det H > 0` at points of `Ω`.
* `w` is `(det D²u)` raised to the real power minus `(n+1)` over `(n+2)`, the real power `Real.rpow` with positive base.
  `w` is written as a function `wfun` on the whole space; the formula is meaningful
  at points of `Ω` and derivatives are taken only there.
* The affine maximal equation `U^{ij} w_{ij} = 0` is the sum over `i, j` of
  `U^{ij}(x) ∂ᵢ∂ⱼ w(x)`, with `∂ᵢ∂ⱼ w` the second Fréchet derivative of `w` at
  `x ∈ Ω`.
-/
def ei {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

def hess {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => iteratedFDeriv ℝ 2 u x ![ei i, ei j]

def wfun {n : ℕ} (u : E n → ℝ) (y : E n) : ℝ :=
  (hess u y).det ^ (-((n : ℝ) + 1) / ((n : ℝ) + 2))

def Ucof {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  (hess u x).det • (hess u x)⁻¹

/-- The affine maximal equation `U^{ij} w_{ij} = 0` on `Ω`. -/
def affineMaximal {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  ∀ x ∈ Ω, ∑ i, ∑ j, Ucof u x i j * iteratedFDeriv ℝ 2 (wfun u) x ![ei i, ei j] = 0

/-!
Completeness (choices).

The induced Euclidean metric of the graph `{(x, u x) : x ∈ Ω}` is, in the chart `x`,
`g_{ij} = δ_{ij} + u_i u_j`, so `g(v, v) = ‖v‖² + ⟪∇u, v⟫²`. The length of a
`C¹` curve `γ` in `Ω` is `∫ √(g(γ', γ')) dt`, which I write as
`curveLength`. The intrinsic distance `d_g(x, y)` is the infimum of lengths of
`C¹` curves in `Ω` from `x` to `y` (on `[0, 1]`). The set of such lengths is
nonempty, since `Ω` is convex and the segment is an admissible curve, and bounded
below by `0`, so `sInf` is the infimum and not junk.

I use the Cauchy form of completeness: every `d_g`-Cauchy sequence in `Ω` converges
to a point of `Ω`. The topology of `d_g` on `Ω` is the Euclidean one (`g` is smooth
and positive definite, so `d_g` and the Euclidean distance are locally bi-Lipschitz
on `Ω`), so "converges" can be read in `ℝⁿ`. The graph is isometric to `(Ω, d_g)`
via `x ↦ (x, u x)`, so this is completeness of the graph with its induced metric.
Derivatives along the curve are `derivWithin` on `[0, 1]`, which is the one-sided
derivative at the endpoints, so curves need only be `C¹` on `[0, 1]`.
-/
def curveLength {n : ℕ} (u : E n → ℝ) (γ : ℝ → E n) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt (‖derivWithin γ (Set.Icc 0 1) t‖ ^ 2 +
      (@inner ℝ _ _ (gradient u (γ t)) (derivWithin γ (Set.Icc 0 1) t)) ^ 2)

def intrinsicDist {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) (x y : E n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → E n, ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ γ 0 = x ∧ γ 1 = y ∧ L = curveLength u γ}

/-- Completeness of the graph of `u` over `Ω` for the induced metric. -/
def GraphComplete {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  ∀ x : ℕ → E n, (∀ k, x k ∈ Ω) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      intrinsicDist u Ω (x k) (x l) < ε) →
    ∃ y ∈ Ω, Tendsto x atTop (𝓝 y)

/-!
The hypotheses of the theorem, stated as separate predicates so that the three
statements below use the same setting.

* `Ω` is nonempty, open and convex.
* `u` is `C^∞` on `Ω`, with positive definite Hessian at every point of `Ω`.
* `u` solves the affine maximal equation on `Ω`.
-/

/-- The standard elliptic paraboloid in `ℝ^{n+1}`: `x_{n+1}` equals one half of the sum of the squares of the first `n` coordinates. -/
def paraboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {p | p (Fin.last n) = (1 / 2) * ∑ i : Fin n, (p i.castSucc) ^ 2}

/-- The graph of `u` over `Ω`, as a subset of `ℝ^{n+1}` in the coordinates
`(x_1, ..., x_n, x_{n+1} = u(x))`. -/
def graphSet {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {p | ∃ x ∈ Ω, (∀ i : Fin n, p i.castSucc = x i) ∧ p (Fin.last n) = u x}

/-!
Choices for the statements.

* "Ω = ℝⁿ and u = one half of xᵀAx plus b·x plus c, with A symmetric positive definite": the
  quadratic form is written as `∑ i, ∑ j, A i j * x i * x j` (with `A` a real
  matrix, `Matrix.PosDef` already includes symmetry), `b · x` as `∑ i, b i * x i`.
  The conclusion holds for all `x ∈ Ω` (which equals `ℝⁿ` by the first conjunct).
* "Affine image": an invertible affine map of `ℝ^{n+1}` is `p ↦ L p + t` with
  `L` a matrix with `IsUnit L.det` (so `L` is invertible) and `t` a vector. The
  standard elliptic paraboloid is `paraboloid n` above (coefficient one half and the
  last coordinate as the height). The graph is `graphSet Ω u`; "the graph is an
  invertible affine image of the paraboloid" means `graphSet Ω u = image of
  paraboloid n under p ↦ L p + t`.
* The abstract's second sentence (immersed hypersurfaces) is not stated; it is
  a separate, more general claim about immersions, not a graph statement, and it
  is recorded here only as a comment.
-/

/-- Main theorem (3 ≤ n ≤ 9): a smooth, locally uniformly convex affine maximal graph
over an open convex `Ω` that is complete for the induced metric is a quadratic
polynomial over all of `ℝⁿ`, with positive definite quadratic part. -/
theorem reading_main (n : ℕ) (hn : 3 ≤ n ∧ n ≤ 9) (Ω : Set (E n)) (u : E n → ℝ)
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hsmooth : ContDiffOn ℝ ∞ u Ω)
    (hpd : ∀ x ∈ Ω, (hess u x).PosDef)
    (hmax : affineMaximal Ω u)
    (hcomp : GraphComplete Ω u) :
    Ω = Set.univ ∧ ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ),
      A.PosDef ∧ ∀ x ∈ Ω, u x = (1 / 2) * (∑ i, ∑ j, A i j * x i * x j)
        + ∑ i, b i * x i + c := sorry

/-- "In particular": the graph is an invertible affine image of the standard elliptic
paraboloid. Same hypotheses as the main theorem. -/
theorem reading_in_particular (n : ℕ) (hn : 3 ≤ n ∧ n ≤ 9) (Ω : Set (E n)) (u : E n → ℝ)
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hsmooth : ContDiffOn ℝ ∞ u Ω)
    (hpd : ∀ x ∈ Ω, (hess u x).PosDef)
    (hmax : affineMaximal Ω u)
    (hcomp : GraphComplete Ω u) :
    ∃ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : Fin (n + 1) → ℝ),
      IsUnit L.det ∧ graphSet Ω u = (fun p => L.mulVec p + t) '' paraboloid n := sorry

/-!
## Comments on the reading

* The abstract's second sentence (connected smooth open locally uniformly convex
  affine complete immersed hypersurfaces that are classically affine maximal are
  paraboloids without an initial graph assumption) is not formalized: it needs
  immersions and their intrinsic affine metric, which are not in the excerpt. I
  did not state it.
* "Locally uniformly convex" is not a separate hypothesis: it is the positive
  definiteness of the Hessian of `u` on `Ω`, which is what `hpd` says (for a graph,
  this is local uniform convexity).
* `Ω` is open, nonempty and convex. `hconv` is used to make the set of lengths in
  `intrinsicDist` nonempty; the text's "domain" means nonempty, open and convex.
* The degenerate ranges `n = 1, 2` are excluded by `hn` and are not claimed here.
-/

end

end ReaderC
