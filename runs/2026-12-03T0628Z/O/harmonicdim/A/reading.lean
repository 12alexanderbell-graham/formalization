import Mathlib

/-!
# Blind reading A of O136: integer-degree harmonic dimension comparison

A Riemannian metric on `ℝⁿ` is written in the one global chart as a smooth field of positive
definite symmetric matrices. Christoffel symbols, the Ricci tensor, the Laplace-Beltrami
operator, the Riemannian distance (an infimum of lengths of continuously differentiable
curves), completeness (Cauchy completeness for that distance), ball volumes and the
asymptotic volume ratio are all defined from it below. Harmonic-function dimensions are
cardinals (`Module.rank` of a span), so an infinite dimension is not collapsed to zero.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ReaderA

/-- `ℝⁿ`, the single global chart, with its Euclidean structure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A metric in the global chart: `x ↦ (g_{ij}(x))`. -/
abbrev MetricField (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

/-- Smooth Riemannian metric: every coefficient `g_{ij}` is `C^∞` and each `g(x)` is positive
definite (Mathlib's `PosDef` over `ℝ` includes symmetry). -/
def IsSmoothMetric {n : ℕ} (g : MetricField n) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧ ∀ x, (g x).PosDef

/-- The Euclidean metric `g_E` (identity matrix everywhere). -/
def gEucl (n : ℕ) : MetricField n := fun _ => 1

/-- Coordinate partial derivative `∂_i f (x)`. It is only applied to functions that are
differentiable (coefficients of a smooth metric, of its inverse, Christoffel symbols, and
`C²` functions and their first partials), so `fderiv` is never a junk value here. -/
noncomputable def pd {n : ℕ} (i : Fin n) (f : E n → ℝ) : E n → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Inverse metric `g^{ij}(x)`; `g(x)` is positive definite hence invertible, so the matrix
inverse is the genuine inverse. -/
noncomputable def ginv {n : ℕ} (g : MetricField n) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  (g x)⁻¹

/-- Christoffel symbols `Γ^k_{ij} = ½ ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ} (g : MetricField n) (k i j : Fin n) : E n → ℝ :=
  fun x => (1 / 2 : ℝ) * ∑ l, ginv g x k l *
    (pd i (fun y => g y j l) x + pd j (fun y => g y i l) x - pd l (fun y => g y i j) x)

/-- Ricci tensor
`R_{ij} = ∂_k Γ^k_{ij} - ∂_j Γ^k_{ik} + Γ^k_{kl} Γ^l_{ij} - Γ^k_{jl} Γ^l_{ik}`
(summation over `k, l`); with this convention the round sphere has positive Ricci curvature. -/
noncomputable def ricci {n : ℕ} (g : MetricField n) (i j : Fin n) (x : E n) : ℝ :=
  (∑ k, (pd k (christoffel g k i j) x - pd j (christoffel g k i k) x)) +
    ∑ k, ∑ l, (christoffel g k k l x * christoffel g l i j x -
      christoffel g k j l x * christoffel g l i k x)

/-- `Ric_g ≥ 0`: `Ric(v, v) ≥ 0` for every point and every tangent vector. -/
def RicciNonneg {n : ℕ} (g : MetricField n) : Prop :=
  ∀ (x : E n) (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, ricci g i j x * v i * v j

/-- Laplace-Beltrami operator `Δ_g u = g^{ij} (∂_i ∂_j u - Γ^k_{ij} ∂_k u)`. -/
noncomputable def laplaceBeltrami {n : ℕ} (g : MetricField n) (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, ginv g x i j * (pd i (pd j u) x - ∑ k, christoffel g k i j x * pd k u x)

/-- `u` is harmonic: classical (`C²`) solution of `Δ_g u = 0` on all of `ℝⁿ`. -/
def IsHarmonic {n : ℕ} (g : MetricField n) (u : E n → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x, laplaceBeltrami g u x = 0

/-- Length `∫₀¹ √(g_{γ(t)}(γ'(t), γ'(t))) dt` of a curve; for a `C¹` curve the integrand is
continuous and the square root is of a nonnegative number (positive definiteness). -/
noncomputable def curveLength {n : ℕ} (g : MetricField n) (γ : ℝ → E n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (∑ i, ∑ j, g (γ t) i j * deriv γ t i * deriv γ t j)

/-- Riemannian distance: infimum of lengths of `C¹` curves `γ` (restricted to `[0,1]`) with
`γ 0 = x`, `γ 1 = y`. The set is nonempty (the segment) and bounded below by `0`, so `sInf` is
the genuine infimum. -/
noncomputable def riemDist {n : ℕ} (g : MetricField n) (x y : E n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ curveLength g γ = L}

/-- Completeness of `(ℝⁿ, d_g)` as a metric space: every `d_g`-Cauchy sequence converges for
`d_g`. -/
def IsCompleteMetric {n : ℕ} (g : MetricField n) : Prop :=
  ∀ x : ℕ → E n, (∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, riemDist g (x p) (x q) < ε) →
    ∃ y, Tendsto (fun p => riemDist g (x p) y) atTop (𝓝 0)

/-- `vol_g B_g(0, R) = ∫_{d_g(0,x) < R} √(det g(x)) dx`, in `ENNReal`
(`det g(x) > 0`). -/
noncomputable def ballVolume {n : ℕ} (g : MetricField n) (R : ℝ) : ENNReal :=
  ∫⁻ x in {x : E n | riemDist g 0 x < R}, ENNReal.ofReal (Real.sqrt (g x).det)

/-- `ω_n`, the Lebesgue volume of the Euclidean unit ball. -/
noncomputable def omega (n : ℕ) : ENNReal := volume (Metric.ball (0 : E n) 1)

/-- `vol_g B_g(0,R) / (ω_n Rⁿ)` as an `ENNReal` quotient. -/
noncomputable def volumeRatio {n : ℕ} (g : MetricField n) (R : ℝ) : ENNReal :=
  ballVolume g R / (omega n * ENNReal.ofReal (R ^ n))

/-- `0 < lim_{R→∞} vol_g B_g(0,R) / (ω_n Rⁿ) < 1`, the limit being required to exist. -/
def AVRStrictlyBetweenZeroOne {n : ℕ} (g : MetricField n) : Prop :=
  ∃ L : ENNReal, 0 < L ∧ L < 1 ∧ Tendsto (volumeRatio g) atTop (𝓝 L)

/-- Euclidean near the origin: `g = I` on a Euclidean neighbourhood of `0`. -/
def EuclideanNearOrigin {n : ℕ} (g : MetricField n) : Prop :=
  ∃ r > 0, ∀ x : E n, ‖x‖ < r → g x = 1

/-- `ℋ_k`: harmonic `u` with `|u(x)| ≤ C_u (1 + d_g(0, x))^k` for every `x`, base point
`o = 0`. -/
def harmonicGrowth {n : ℕ} (g : MetricField n) (k : ℕ) : Set (E n → ℝ) :=
  {u | IsHarmonic g u ∧ ∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + riemDist g 0 x) ^ k}

/-- `h_k = dim_ℝ ℋ_k` as a cardinal: the rank of the real span of `ℋ_k` (which is `ℋ_k`
itself, a linear subspace). An infinite dimension is an infinite cardinal. -/
noncomputable def hdim {n : ℕ} (g : MetricField n) (k : ℕ) : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ (harmonicGrowth g k))

/-- Harmonic polynomials of degree at most `k` in `n` variables (algebraic Laplacian). -/
def harmonicPolys (n k : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | p.totalDegree ≤ k ∧
    ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0}

/-- The Euclidean harmonic-polynomial dimension (as a cardinal). -/
noncomputable def harmonicPolyDim (n k : ℕ) : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ (harmonicPolys n k))

/-- Theorem thm:main. -/
theorem reading_thm_main :
    ∃ n k : ℕ, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ ∃ g : MetricField n,
      IsSmoothMetric g ∧ IsCompleteMetric g ∧ RicciNonneg g ∧
      hdim (gEucl n) k < hdim g k ∧
      EuclideanNearOrigin g ∧ AVRStrictlyBetweenZeroOne g := sorry

/-- "The choices `n = 16` and `k = 50000` are permitted." -/
theorem reading_choices_16_50000 :
    ∃ g : MetricField 16,
      IsSmoothMetric g ∧ IsCompleteMetric g ∧ RicciNonneg g ∧
      hdim (gEucl 16) 50000 < hdim g 50000 ∧
      EuclideanNearOrigin g ∧ AVRStrictlyBetweenZeroOne g := sorry

/-- The abstract's first sentence: dimension larger than the Euclidean harmonic-polynomial
dimension. -/
theorem reading_abstract_sentence1 :
    ∃ n k : ℕ, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ ∃ g : MetricField n,
      IsCompleteMetric g ∧ IsSmoothMetric g ∧ RicciNonneg g ∧
      harmonicPolyDim n k < hdim g k := sorry

/-- The abstract's first two sentences for the same metric, without the clause on tangent
cones at infinity (not expressible here, see the comments). -/
theorem reading_abstract_sentences12_without_tangent_cones :
    ∃ n k : ℕ, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ ∃ g : MetricField n,
      IsCompleteMetric g ∧ IsSmoothMetric g ∧ RicciNonneg g ∧
      harmonicPolyDim n k < hdim g k ∧
      EuclideanNearOrigin g ∧ AVRStrictlyBetweenZeroOne g := sorry

/-- (eq:euclidean-comparator) for Euclidean space, `k ≥ 1`; `n ≥ 1` so that the natural
subtractions `n + k - 1` and `n + k - 2` and `k - 1` are not truncated. -/
theorem reading_euclidean_comparator (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    hdim (gEucl n) k =
      ((Nat.choose (n + k - 1) k + Nat.choose (n + k - 2) (k - 1) : ℕ) : Cardinal) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Metric. `g : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` in the single global chart
   `EuclideanSpace ℝ (Fin n)`; smooth means each coefficient is `ContDiff ℝ ∞` (the
   `ContDiff`-scoped `∞`, i.e. `C^∞`, not analytic); symmetric positive definite is
   `Matrix.PosDef` (which includes `IsHermitian`, i.e. symmetry over `ℝ`). The manifold is `ℝⁿ`
   itself, connected and without boundary.
2. Christoffel symbols, Ricci tensor and Laplace-Beltrami are the coordinate formulas written
   in the docstrings. Ricci convention:
   `R_ij = ∂_k Γ^k_ij - ∂_j Γ^k_ik + Γ^k_kl Γ^l_ij - Γ^k_jl Γ^l_ik`, for which the round sphere
   has positive Ricci. `Ric ≥ 0` is `Ric_x(v, v) ≥ 0` for all `x`, `v`. The Laplacian is
   `g^ij (∂_i ∂_j u - Γ^k_ij ∂_k u)`, equal to the divergence form (no square root or division
   needed). Partial derivatives are `fderiv` in the direction `EuclideanSpace.single i 1`; they
   are only taken of functions that are differentiable (smooth coefficients, the smooth inverse
   of a smooth positive definite field, Christoffel symbols, `C²` functions and their first
   partials), so no `fderiv` junk arises. The matrix inverse is of an invertible matrix.
3. Harmonic: `C²` and `Δ_g u = 0` everywhere (classical); by elliptic regularity this is the same
   space as smooth or weak harmonic functions.
4. Distance: infimum of lengths over curves `γ : ℝ → ℝⁿ` that are `C¹` (`ContDiff ℝ 1`), used on
   `[0,1]` with `γ 0 = x`, `γ 1 = y`. Piecewise `C¹` curves give the same infimum (smoothing at
   corners costs arbitrarily little length), so this is the usual `d_g`. `deriv γ t` is a true
   derivative; the integrand is continuous on `[0,1]`, so the interval integral is genuine; the
   square root is of a nonnegative quadratic form value. The set of lengths is nonempty and
   bounded below by `0`, so the real `sInf` is the true infimum.
5. Completeness: Cauchy completeness of `(ℝⁿ, d_g)` written out with sequences (by
   Hopf-Rinow equivalent to geodesic completeness). `d_g` induces the usual topology of `ℝⁿ`;
   that is a theorem, not part of the definitions.
6. Ball volume: `∫⁻` over `{x | d_g(0,x) < R}` of `√det g` against Lebesgue measure, in `ENNReal`
   (no `toReal`); `ω_n` is the Lebesgue measure of the Euclidean unit ball of `ℝⁿ`; the ratio is
   an `ENNReal` quotient, so `ω_n Rⁿ > 0` for `R > 0` and no division by zero matters for large
   `R`. "`0 < lim < 1`" is read as: the limit as `R → ∞` exists (in `ENNReal`) and lies strictly
   between `0` and `1`. (Under `Ric ≥ 0` Bishop-Gromov makes the ratio monotone so the limit
   always exists; I still require existence explicitly.) The `R` in `ω_n Rⁿ` is read as real.
7. Euclidean near the origin: `g(x) = I` for `‖x‖ < r`, some `r > 0` (the global chart is the
   Euclidean one near `0`).
8. `ℋ_k`: growth exponent `k : ℕ` (integer degree); base point `o = 0`; constant `C_u` real
   (finite) and the bound holds at every `x`. `h_k` is `Module.rank ℝ (span ℝ ℋ_k)`, a cardinal;
   `ℋ_k` is a linear subspace, so its span is itself. Possibly infinite dimensional `ℋ_k` is
   allowed: then `h_k` is an infinite cardinal, and "`h_k(g) > h_k(g_E)`" is the strict cardinal
   order (`Module.finrank`, which would read zero, is not used). "dimension greater than `N`" is
   thereby equivalent to the existence of `N + 1` linearly independent elements of `ℋ_k`.
9. `h_k(ℝⁿ, g_E)` in thm:main is computed with the same definitions applied to the constant
   identity metric (whose distance is the Euclidean one), rather than by substituting the
   binomial formula; the comparator theorem states the formula separately.
10. (eq:euclidean-comparator) is stated for `k ≥ 1` as printed, with the extra hypothesis
    `n ≥ 1` (the text's `n` is a manifold dimension; for `n = 0` the formula fails and the
    natural subtraction `n + k - 2` would truncate when `k = 1`). With `n ≥ 1`, `k ≥ 1` none of
    the subtractions truncate.
11. The abstract's first sentence compares with "the Euclidean harmonic-polynomial dimension",
    defined here directly as the rank of the span of real harmonic polynomials of total degree at
    most `k` (`MvPolynomial`, algebraic Laplacian `∑ ∂_i ∂_i p = 0`), rather than through `h_k` of
    `g_E`. "pointwise polynomial growth at most `k`" is the same `ℋ_k`.
12. The abstract's second sentence also asserts "nonunique tangent cones at infinity". Tangent
    cones at infinity are pointed Gromov-Hausdorff limits of rescalings `(ℝⁿ, R_i⁻² g, 0)`;
    Mathlib has Gromov-Hausdorff distance only for nonempty compact metric spaces, not pointed
    convergence of proper spaces, so I cannot state that clause; the theorem
    `reading_abstract_sentences12_without_tangent_cones` states the rest of the two sentences.
13. "The choices n = 16 and k = 50000 are permitted" is read as thm:main with those values
    (16 is even and at least 8, 50000 is at least 2).
-/
