import Mathlib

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
