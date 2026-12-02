import Mathlib

-- ===== reader A: runs/2026-12-02T2228Z/O/affine/A/reading.lean (verbatim apart from the import line) =====

/-!
# Reader A: the affine Bernstein theorem in dimensions three through nine (O121)

A blind reading of the abstract, the setting and the main theorem of the introduction. All
definitions are written from the source text; the claims are the `theorem reading…` statements
and are left as `sorry`.
-/

namespace ReaderA

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

/-- `ℝⁿ`, written as Euclidean space on `Fin n`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `i`-th standard basis vector of `ℝⁿ`. -/
def stdVec {n : ℕ} (i : Fin n) : Rn n := EuclideanSpace.single i 1

/-- The Hessian matrix `D²f(x)_{ij} = ∂_i ∂_j f(x)`, read off the second Fréchet derivative.
It is the genuine Hessian at points of an open set on which `f` is `C²`. -/
def hessMat {n : ℕ} (f : Rn n → ℝ) (x : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) x (stdVec i) (stdVec j)

/-- `U^{ij} = det(D²u) (D²u)⁻¹_{ij}`. -/
def cofU {n : ℕ} (u : Rn n → ℝ) (x : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  (hessMat u x).det • (hessMat u x)⁻¹

/-- `w = (det D²u)^{-(n+1)/(n+2)}`, a real power (`Real.rpow`); on the domain the base is
positive because the Hessian is positive definite. -/
def wFun (n : ℕ) (u : Rn n → ℝ) (x : Rn n) : ℝ :=
  (hessMat u x).det ^ (-((n : ℝ) + 1) / ((n : ℝ) + 2))

/-- The affine maximal equation `U^{ij} w_{ij} = 0` on `Ω` (summation over `i, j`). -/
def AffineMaximal {n : ℕ} (Ω : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  ∀ x ∈ Ω, ∑ i, ∑ j, cofU u x i j * hessMat (wFun n u) x i j = 0

/-- Speed of a curve `γ` in `Ω` for the induced metric `g_{ij} = δ_{ij} + u_i u_j`:
`√(g(γ', γ')) = √(‖γ'‖² + (Du(γ) γ')²)`, which is also the Euclidean speed of the lifted
curve `t ↦ (γ t, u (γ t))` on the graph. -/
def gSpeed {n : ℕ} (u : Rn n → ℝ) (γ : ℝ → Rn n) (t : ℝ) : ℝ :=
  Real.sqrt (‖deriv γ t‖ ^ 2 + (fderiv ℝ u (γ t) (deriv γ t)) ^ 2)

/-- Completeness of the graph of `u` over `Ω` for the induced metric: every `C¹` curve
`γ : (0,1) → Ω` of finite `g`-length converges, as `t → 1⁻`, to a point of `Ω`.
(For a length metric this is equivalent to metric completeness; see the comment block.) -/
def GraphComplete {n : ℕ} (Ω : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  ∀ γ : ℝ → Rn n, ContDiffOn ℝ 1 γ (Set.Ioo 0 1) → Set.MapsTo γ (Set.Ioo 0 1) Ω →
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (gSpeed u γ t)) < ⊤ →
      ∃ p ∈ Ω, Tendsto γ (𝓝[<] 1) (𝓝 p)

/-- The hypotheses of the theorem, collected. -/
structure Hyp (n : ℕ) (Ω : Set (Rn n)) (u : Rn n → ℝ) : Prop where
  nonempty : Ω.Nonempty
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  smooth : ContDiffOn ℝ ∞ u Ω
  posDef : ∀ x ∈ Ω, (hessMat u x).PosDef
  maximal : AffineMaximal Ω u
  complete : GraphComplete Ω u

/-- The graph `{(x, u(x)) : x ∈ Ω} ⊆ ℝⁿ × ℝ = ℝⁿ⁺¹`. -/
def graphSet {n : ℕ} (Ω : Set (Rn n)) (u : Rn n → ℝ) : Set (Rn n × ℝ) :=
  {p | p.1 ∈ Ω ∧ p.2 = u p.1}

/-- The standard elliptic paraboloid `{(y, ‖y‖²) : y ∈ ℝⁿ}`. -/
def stdParaboloid (n : ℕ) : Set (Rn n × ℝ) :=
  {p | p.2 = ‖p.1‖ ^ 2}

/-- Main theorem: for `3 ≤ n ≤ 9`, `Ω = ℝⁿ` and `u(x) = ½ xᵀAx + b·x + c` with `A`
symmetric positive definite. -/
theorem readingMain (n : ℕ) (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (Ω : Set (Rn n)) (u : Rn n → ℝ)
    (h : Hyp n Ω u) :
    Ω = Set.univ ∧
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ A.PosDef ∧ ∃ b : Rn n, ∃ c : ℝ,
        ∀ x : Rn n, u x = (1 / 2) * ∑ i, ∑ j, x i * A i j * x j + ∑ i, b i * x i + c :=
  sorry

/-- "In particular, the graph is an invertible affine image of the standard elliptic
paraboloid." -/
theorem readingInParticular (n : ℕ) (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (Ω : Set (Rn n))
    (u : Rn n → ℝ) (h : Hyp n Ω u) :
    ∃ T : (Rn n × ℝ) ≃ᵃ[ℝ] (Rn n × ℝ), graphSet Ω u = T '' stdParaboloid n :=
  sorry

/- The abstract's second sentence (connected smooth open, i.e. noncompact and without boundary,
affine-complete locally uniformly convex immersed hypersurfaces that are classically affine
maximal, in dimensions three through nine, are elliptic paraboloids) is not stated: it needs the
Blaschke (affine) metric and affine mean curvature of an immersion, which I do not build here. -/

end

end ReaderA

/-
Ambiguities and choices (Reader A).

* Domain and function. `Ω ⊆ ℝⁿ` is a set in `EuclideanSpace ℝ (Fin n)`, assumed nonempty, open
  and convex. `u` is a function on all of `ℝⁿ` whose values off `Ω` play no role: every
  hypothesis only looks at points of the open set `Ω` (or at curves in `Ω`).

* Smoothness. `u ∈ C^∞(Ω)` is `ContDiffOn ℝ ∞ u Ω` with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, i.e.
  `C^n` for every finite `n`. `ω` would be real-analyticity, a stronger hypothesis than the
  text's `C^∞`, so it is not used.

* Hessian. `D²u(x)_{ij}` is `fderiv ℝ (fderiv ℝ u) x eᵢ eⱼ`. Because `Ω` is open and `u` is `C^∞`
  on `Ω`, `fderiv ℝ u` agrees near each `x ∈ Ω` with the true derivative and is differentiable
  there, so this is the genuine Hessian (not a junk zero). Positive-definite Hessian is Mathlib's
  `Matrix.PosDef` at every `x ∈ Ω` (for real matrices this includes symmetry).

* `U^{ij}` is `det(D²u) • (D²u)⁻¹`; Mathlib's matrix inverse is junk for singular matrices, but
  on `Ω` the Hessian is positive definite, hence invertible, so the inverse is genuine (and `U`
  is the cofactor/adjugate matrix).

* `w = (det D²u)^{-(n+1)/(n+2)}` is `Real.rpow` with exponent `-(n+1)/(n+2)` computed in `ℝ`
  (denominator `n+2 > 0`); on `Ω` the base is `det D²u > 0` (positive definite), so neither a
  negative base nor a zero base occurs. `w` is `C^∞` on `Ω` (determinant of the `C^∞` Hessian,
  positive, composed with a power that is smooth on `(0,∞)`), so its Hessian `w_{ij}`, computed
  with `hessMat` at points of the open set `Ω`, is genuine.

* The affine maximal equation is `∑_{i,j} U^{ij} w_{ij} = 0` at every point of `Ω`.

* Completeness for the induced Euclidean metric `g_{ij} = δ_{ij} + u_i u_j`. I use the intrinsic
  (length) metric of the graph, not the extrinsic Euclidean distance of `ℝⁿ⁺¹`. A `C¹` curve
  `γ : (0,1) → Ω` has `g`-length `∫ √(‖γ'‖² + (Du(γ)γ')²) dt`, which is the Euclidean length of
  the lifted curve `(γ, u∘γ)` on the graph. `GraphComplete` says: every such curve of finite
  length converges in `Ω` as `t → 1⁻`. This is equivalent to completeness of the intrinsic
  length metric: if the metric is complete, a finite-length curve is Cauchy as `t → 1⁻` and
  converges; conversely a nonconvergent Cauchy sequence (with summable consecutive distances)
  can be joined by nearly minimizing piecewise-`C¹` arcs, reparametrized to a `C¹` curve with
  vanishing speed at the junctions, giving a finite-length curve with no limit in `Ω`. It is
  also the "every finite-length divergent curve" form of Hopf–Rinow. The length is a lower
  Lebesgue integral in `ℝ≥0∞` (no junk Bochner zero for a non-integrable speed), and finiteness
  is `< ⊤`. `deriv γ t` is genuine on the open interval `(0,1)` where `γ` is `C¹`, and
  `fderiv ℝ u (γ t)` is genuine because `γ t ∈ Ω`.

* Conclusion. `Ω = Set.univ` and `u(x) = ½ ∑ᵢⱼ xᵢ Aᵢⱼ xⱼ + ∑ᵢ bᵢ xᵢ + c` for all `x`, with
  `A` symmetric (`Matrix.IsSymm`, stated explicitly even though `PosDef` already includes it)
  and positive definite, `b ∈ ℝⁿ`, `c ∈ ℝ`.

* "In particular". The ambient `ℝⁿ⁺¹` is `ℝⁿ × ℝ`; the graph is `{(x, u x) : x ∈ Ω}`. The standard
  elliptic paraboloid is `{(y, ‖y‖²)}` (any other normalization such as `‖y‖²/2` is itself an
  invertible affine image of this one, so the claim does not depend on the choice). "Invertible
  affine image" means the image under an affine equivalence `T : ℝⁿ⁺¹ ≃ᵃ[ℝ] ℝⁿ⁺¹`. The statement
  is kept with the same hypotheses as the theorem.

* Dimensions: `3 ≤ n ≤ 9` as two hypotheses on `n : ℕ`.

* The abstract's second sentence is recorded as a comment only (immersed hypersurfaces with the
  affine metric are not built).
-/

-- ===== reader B: runs/2026-12-02T2228Z/O/affine/B/reading.lean (verbatim apart from the import line) =====

/-!
Reader B, family affine: the affine Bernstein theorem in dimensions three through nine.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ReaderB

/-- The space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Basis vector `e_i`. -/
noncomputable def e {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

/-- Hessian matrix `(u_{ij}(x))` of `u` at `x`, from the second Fréchet derivative. -/
noncomputable def hess {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ u) x (e i) (e j)

/-- `U^{ij} = det(D²u) (D²u)⁻¹_{ij}`. -/
noncomputable def cofac {n : ℕ} (u : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  (hess u x).det • (hess u x)⁻¹

/-- `w = (det D²u)^{-(n+1)/(n+2)}` (real power; the base is positive on `Ω` where the Hessian is
positive definite). -/
noncomputable def wfun {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  (hess u x).det ^ (-((n : ℝ) + 1) / ((n : ℝ) + 2))

/-- Smoothness `C^∞` on `Ω`: `ContDiffOn ℝ ∞ u Ω` (finite-order smooth to every order). -/
def IsSmoothOn {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ContDiffOn ℝ ∞ u Ω

/-- Positive definite Hessian on `Ω`. -/
def PosDefHess {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, (hess u x).PosDef

/-- The affine maximal equation `U^{ij} w_{ij} = 0` on `Ω`. -/
def AffineMaximal {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ x ∈ Ω, ∑ i, ∑ j, cofac u x i j * fderiv ℝ (fderiv ℝ (wfun u)) x (e i) (e j) = 0

/-- Length, for the induced metric `g_{ij} = δ_{ij} + u_i u_j`, of a curve `γ` on `(0,1)`:
`∫ sqrt(|γ'|² + (du(γ)·γ')²)`, as an extended-real lintegral. -/
noncomputable def glength {n : ℕ} (u : E n → ℝ) (γ : ℝ → E n) : ENNReal :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (‖deriv γ t‖ ^ 2 + (fderiv ℝ u (γ t) (deriv γ t)) ^ 2))

/-- Completeness of the graph for the induced metric: every `C¹` curve in `Ω` of finite `g`-length
converges, as `t → 1`, to a point of `Ω` (no finite-length curve escapes to the boundary of `Ω`). -/
def GraphComplete {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Prop :=
  ∀ γ : ℝ → E n, ContDiffOn ℝ 1 γ (Set.Ioo 0 1) → (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Ω) →
    glength u γ < ⊤ → ∃ p ∈ Ω, Tendsto γ (𝓝[<] 1) (𝓝 p)

/-- The quadratic `½ xᵀAx + b·x + c`. -/
noncomputable def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : E n) (c : ℝ) (x : E n) : ℝ :=
  (∑ i, ∑ j, x i * A i j * x j) / 2 + ∑ i, b i * x i + c

/-- Graph of `u` over `Ω` in `ℝⁿ × ℝ`. -/
def graph {n : ℕ} (u : E n → ℝ) (Ω : Set (E n)) : Set (E n × ℝ) :=
  {p | p.1 ∈ Ω ∧ p.2 = u p.1}

/-- Standard elliptic paraboloid `{(y, ½|y|²)}`. -/
def paraboloid (n : ℕ) : Set (E n × ℝ) := {p | p.2 = ‖p.1‖ ^ 2 / 2}

/-- Common hypotheses. -/
def Hyp {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ Convex ℝ Ω ∧ IsSmoothOn u Ω ∧ PosDefHess u Ω ∧ AffineMaximal u Ω ∧
    GraphComplete u Ω

/-- Main theorem: `Ω = ℝⁿ` and `u` is a positive definite quadratic polynomial. -/
theorem readingMain : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ∀ (Ω : Set (E n)) (u : E n → ℝ), Hyp Ω u →
    Ω = Set.univ ∧ ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ ∃ (b : E n) (c : ℝ),
      ∀ x, u x = quad A b c x := sorry

/-- "In particular": the graph is an invertible affine image of the standard paraboloid. -/
theorem readingInParticular : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ∀ (Ω : Set (E n)) (u : E n → ℝ), Hyp Ω u →
    ∃ T : (E n × ℝ) ≃ᵃ[ℝ] (E n × ℝ), T '' paraboloid n = graph u Ω := sorry

/-!
Ambiguities and choices.
* Smoothness: `ContDiffOn ℝ ∞ u Ω`, i.e. `C^∞` (all finite orders). Not `ω` (analytic),
  which is stronger and not what the text says; in this Mathlib `⊤ : ℕ∞ω` is `ω`, so `∞` is used.
* Hessian via `fderiv` of `fderiv`; `Ω` open and `u` smooth there, so these are the true derivatives on
  `Ω` (no junk). Positive definiteness `Matrix.PosDef` (symmetric, positive on nonzero vectors) on `Ω`
  gives `det > 0`, so `(hess)⁻¹` is a genuine inverse and the real power in `wfun` has positive base.
  `wfun` is defined on all of `E n` by the same formula; only its second derivatives at points of `Ω`
  are used, where it is smooth, so `fderiv` is not junk there. `U^{ij}` is `det • inverse`, as in text.
* Completeness: intrinsic notion: (by Hopf-Rinow-type equivalence) the graph with induced metric is
  complete iff every finite-length `C¹` curve `(0,1) → Ω` has a limit in `Ω` at `t → 1`. The length is the
  integral of `sqrt(|γ'|² + (du·γ')²)` (the graph's length, since `g = δ + du ⊗ du`); this is the
  intrinsic length metric, not extrinsic Euclidean distance. Only `C¹` (not piecewise) curves are
  used, and finite-length curves only at the end `t → 1`; both are equivalent by reparametrisation.
  Lintegral in `ENNReal` avoids Bochner junk.
* `deriv γ t` is junk only at non-differentiable points, but `γ` is `C¹` on the open interval.
* "Standard paraboloid": `{(y, |y|²/2)} ⊂ ℝⁿ × ℝ`. "Invertible affine image": image under an
  `AffineEquiv` of `ℝⁿ × ℝ`.
* The abstract's second sentence (connected smooth open affine-complete locally uniformly convex
  classically affine maximal immersed hypersurfaces, no graph assumption, with affine completeness of
  the affine metric) is not stated: it needs immersed hypersurfaces and the affine metric, not set up.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T2228Z/O/affine/C/reading.lean (verbatim apart from the import line) =====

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

