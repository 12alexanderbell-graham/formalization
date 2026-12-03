import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory Filter Topology Matrix
open scoped ENNReal ContDiff

namespace ReaderB

/-! Blind reading B of O136: integer-degree harmonic dimension comparison.
See the comment block at the end of the file for every choice. -/

/-- The one global chart: `ℝⁿ` with its Euclidean structure (used only for coordinates,
derivatives and Lebesgue measure). -/
abbrev Ex (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A metric tensor: a field of matrices `g x`, smooth entrywise, symmetric and positive definite. -/
structure IsMetric (n : ℕ) (g : Ex n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)
  symm : ∀ x, (g x).transpose = g x
  posdef : ∀ x (v : Fin n → ℝ), v ≠ 0 → 0 < v ⬝ᵥ (g x *ᵥ v)

/-- Partial derivative `∂_k f (x)` as the derivative along the `k`-th coordinate line. -/
noncomputable def pd {n : ℕ} (k : Fin n) (f : Ex n → ℝ) (x : Ex n) : ℝ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single k (1 : ℝ))) 0

/-- Christoffel symbols `Γ^a_{bc} = ½ ∑_l g^{al} (∂_b g_{cl} + ∂_c g_{bl} - ∂_l g_{bc})`;
`g⁻¹` is the matrix inverse (the matrix is invertible as it is positive definite). -/
noncomputable def Gam {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (x : Ex n)
    (a b c : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ a l *
    (pd b (fun y => g y c l) x + pd c (fun y => g y b l) x - pd l (fun y => g y b c) x)

/-- Ricci tensor `R_{jk} = ∂_i Γ^i_{jk} - ∂_k Γ^i_{ij} + Γ^i_{ip} Γ^p_{jk} - Γ^i_{kp} Γ^p_{ij}`
(the convention in which the round sphere has positive Ricci curvature). -/
noncomputable def Ric {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (x : Ex n)
    (j k : Fin n) : ℝ :=
  ∑ i, (pd i (fun y => Gam g y i j k) x - pd k (fun y => Gam g y i i j) x +
    ∑ p, (Gam g x i i p * Gam g x p j k - Gam g x i k p * Gam g x p i j))

/-- `Ric_g ≥ 0`: the quadratic form of the Ricci tensor is nonnegative at every point. -/
def RicNonneg {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (x : Ex n) (v : Fin n → ℝ), 0 ≤ ∑ j, ∑ k, Ric g x j k * v j * v k

/-- Laplace–Beltrami operator `Δ_g u = (det g)^{-1/2} ∑_i ∂_i ((det g)^{1/2} ∑_j g^{ij} ∂_j u)`. -/
noncomputable def lap {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (u : Ex n → ℝ)
    (x : Ex n) : ℝ :=
  (Real.sqrt (g x).det)⁻¹ *
    ∑ i, pd i (fun y => Real.sqrt (g y).det * ∑ j, (g y)⁻¹ i j * pd j u y) x

/-- `u` is `g`-harmonic: `C²` and `Δ_g u = 0` everywhere. -/
def IsHarmonic {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (u : Ex n → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x, lap g u x = 0

/-- Length of a curve `γ` on `[0,1]`: `∫₀¹ √(γ'ᵀ g(γ) γ') dt`. -/
noncomputable def curveLength {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Ex n) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt (∑ i, ∑ j, (deriv γ t) i * g (γ t) i j * (deriv γ t) j)

/-- Riemannian distance: the infimum of lengths of `C¹` curves `γ : ℝ → ℝⁿ` with `γ 0 = x`,
`γ 1 = y` (length measured on `[0,1]`). -/
noncomputable def dg {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (x y : Ex n) : ℝ :=
  sInf {L | ∃ γ : ℝ → Ex n, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ curveLength g γ = L}

/-- Completeness of `d_g`: every `d_g`-Cauchy sequence `d_g`-converges. -/
def DgComplete {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : ℕ → Ex n, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, dg g (u m) (u k) < ε) →
    ∃ p, Tendsto (fun m => dg g (u m) p) atTop (𝓝 0)

/-- Riemannian volume of the open `d_g`-ball about `0` of radius `R`, in `ℝ≥0∞`. -/
noncomputable def volBall {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : Ex n | dg g 0 x < R}, ENNReal.ofReal (Real.sqrt (g x).det)

/-- `ω_n`, the Euclidean volume of the unit ball. -/
noncomputable def omega (n : ℕ) : ℝ≥0∞ := (volume : Measure (Ex n)) (Metric.ball (0 : Ex n) 1)

/-- The space `ℋ_k` of harmonic functions with `|u x| ≤ C (1 + d_g(0,x))^k`. -/
def Hk {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Set (Ex n → ℝ) :=
  {u | IsHarmonic g u ∧ ∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + dg g 0 x) ^ k}

/-- "`dim ℋ_k > N`": there are `N + 1` linearly independent elements of `ℋ_k`
(true also if `ℋ_k` is infinite dimensional). -/
def DimGT {n : ℕ} (g : Ex n → Matrix (Fin n) (Fin n) ℝ) (k N : ℕ) : Prop :=
  ∃ f : Fin (N + 1) → (Ex n → ℝ), LinearIndependent ℝ f ∧ ∀ i, f i ∈ Hk g k

/-- The Euclidean count `C(n+k-1,k) + C(n+k-2,k-1)` (used only for `1 ≤ n`, `1 ≤ k`,
where the natural subtractions are genuine). -/
def eucCount (n k : ℕ) : ℕ := Nat.choose (n + k - 1) k + Nat.choose (n + k - 2) (k - 1)

/-- The Euclidean metric tensor. -/
def gE (n : ℕ) : Ex n → Matrix (Fin n) (Fin n) ℝ := fun _ => 1

/-- All listed properties of Theorem thm:main for given `n k g` (the limit exists). -/
def MainProps (n k : ℕ) (g : Ex n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMetric n g ∧ DgComplete g ∧ RicNonneg g ∧ DimGT g k (eucCount n k) ∧
  (∃ ε > 0, ∀ x : Ex n, ‖x‖ < ε → g x = 1) ∧
  ∃ L : ℝ≥0∞, 0 < L ∧ L < 1 ∧
    Tendsto (fun R : ℝ => volBall g R / (ENNReal.ofReal R ^ n * omega n)) atTop (𝓝 L)

/-- Theorem thm:main. -/
theorem readingMain :
    ∃ n k : ℕ, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ ∃ g : Ex n → Matrix (Fin n) (Fin n) ℝ,
      MainProps n k g := sorry

/-- "the choices `n = 16` and `k = 50000` are permitted". -/
theorem reading_n16_k50000 :
    ∃ g : Ex 16 → Matrix (Fin 16) (Fin 16) ℝ, MainProps 16 50000 g := sorry

/-- The abstract's sentence as printed, except for nonunique tangent cones (not expressible,
see the comment block). -/
theorem readingAbstract :
    ∃ n k : ℕ, Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧ ∃ g : Ex n → Matrix (Fin n) (Fin n) ℝ,
      IsMetric n g ∧ DgComplete g ∧ RicNonneg g ∧ DimGT g k (eucCount n k) ∧
      (∃ ε > 0, ∀ x : Ex n, ‖x‖ < ε → g x = 1) ∧
      ∃ L : ℝ≥0∞, 0 < L ∧ L < 1 ∧
        Tendsto (fun R : ℝ => volBall g R / (ENNReal.ofReal R ^ n * omega n)) atTop (𝓝 L)
    := sorry

/-- (eq:euclidean-comparator): on `(ℝⁿ, g_E)`, for `1 ≤ n`, `1 ≤ k`, `ℋ_k` has dimension
`eucCount n k`: it is spanned by a linearly independent family of that many elements of `ℋ_k`. -/
theorem readingEuclideanCount (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ f : Fin (eucCount n k) → (Ex n → ℝ), LinearIndependent ℝ f ∧ (∀ i, f i ∈ Hk (gE n) k) ∧
      Hk (gE n) k ⊆ (Submodule.span ℝ (Set.range f) : Set (Ex n → ℝ)) := sorry

/-
AMBIGUITIES AND CHOICES (harmonicdim).
* Manifold: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, metric `g : Ex n → Matrix (Fin n) (Fin n) ℝ`.
  "Smooth" is entrywise `ContDiff ℝ ∞` (the `∞` of `open scoped ContDiff`, not analytic `ω`);
  symmetric and positive definite (`0 < v ⬝ᵥ g x *ᵥ v` for `v ≠ 0`) are `IsMetric` fields.
* Derivatives: `pd` is `deriv` along coordinate lines. It is applied to smooth maps only
  (entries of `g`; then `Γ`, which is smooth since `g⁻¹` is smooth for positive definite `g`;
  `√det g`, positive; `∂_j u` for `C²` `u`), so no `deriv` of a non-differentiable map arises
  for metrics with `IsMetric`; for non-metrics `Gam`, `Ric` are meaningless and unused.
  Matrix inverse `(g x)⁻¹` is the true inverse because `det ≠ 0`; `√det g` has positive argument.
* Ricci: `R_{jk} = ∂_iΓ^i_{jk} - ∂_kΓ^i_{ij} + Γ^i_{ip}Γ^p_{jk} - Γ^i_{kp}Γ^p_{ij}` (sphere
  positive). `Ric ≥ 0` is nonnegativity of `∑ R_{jk} v_j v_k` for all `x` and `v`.
* Laplace–Beltrami in divergence form; harmonic means `C²` and `Δ_g u = 0` pointwise.
* Distance: infimum over `C¹` curves `γ : ℝ → ℝⁿ` (defined on all of ℝ, only `[0,1]` matters for
  endpoints and length) of `∫₀¹ √(γ'ᵀ g γ')`. Piecewise `C¹` curves give the same infimum on a
  Riemannian manifold. The set of lengths is nonempty (the segment) and bounded below by `0`, and
  the integrand is continuous, so there is no empty/unbounded `sInf` and no non-integrable Bochner
  integral. `sInf` is in `ℝ`.
* Completeness: every `d_g`-Cauchy sequence converges for `d_g` (this is completeness of
  the metric space `(ℝⁿ, d_g)`; I do not build a `MetricSpace` instance).
* Volume: `∫ √det g` over the open `d_g`-ball in `ℝ≥0∞` (`lintegral`, no junk). `ω_n` is Lebesgue
  volume of the unit ball in `ℝ≥0∞`. The ratio `vol/(R^n ω_n)` is in `ℝ≥0∞`; for `R > 0` the
  denominator is positive and finite, so no `x/0` junk occurs eventually. "`0 < lim < 1`": the limit
  is required to exist (`Tendsto` to some `L : ℝ≥0∞` with `0 < L < 1`; `L = ⊤` is thus excluded).
* "Euclidean near the origin": `g x = 1` (identity matrix) for all `‖x‖ < ε`, some `ε > 0`.
* `ℋ_k`: harmonic `u` with `|u x| ≤ C (1 + d_g(0,x))^k` for all `x`, some real `C`; base point
  `0`. `dim ℋ_k > N` is `N + 1` linearly independent elements of `ℋ_k` (also true if `ℋ_k` is
  infinite dimensional; the paper does not say whether `ℋ_k` is finite dimensional, this form is
  the weakest dimension reading and avoids `Module.finrank`, which is `0` in the infinite case).
  `ℋ_k` is a `Set`, not a `Submodule` (closure under sums is a theorem not proved here).
* eucCount uses natural subtraction `n+k-1`, `n+k-2`, `k-1`; I only use it with `1 ≤ n`,
  `1 ≤ k` where nothing truncates; `Main`/abstract have `n ≥ 8`, `k ≥ 2`.
  `n = 16`, `k = 50000`: the binomial is never evaluated.
* eq:euclidean-comparator is stated for `n ≥ 1` and `k ≥ 1`, as an exact count: a family of
  `eucCount n k` independent elements spanning `ℋ_k(g_E)`. The paper's `d_{g_E}` is my `dg`
  for `g = 1`, so Euclidean harmonic functions of growth `≤ k` are literally those of the paper.
* Abstract sentence: nonunique tangent cones at infinity is omitted. It needs pointed
  Gromov–Hausdorff limits of the rescaled non-compact spaces `(ℝⁿ, d_g / R_i, 0)`, which need a
  `MetricSpace` structure on `d_g` (not constructed here) and pointed GH convergence (not in
  Mathlib: only compact `GHSpace`). So that conjunct of the abstract is missing, and
  `readingAbstract` has the same content as `MainProps` (also "strictly between zero and one"
  read as the existence of the limit).
* "complete smooth metric ... with nonnegative Ricci" and "n even": `Even n`.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of O136, "A counterexample to integer-degree harmonic dimension
comparison". Source used: harmonicdim/sources/harmonicdim.tex only.

Setting: a smooth Riemannian metric on R^n written in the one global chart as a
smooth field of positive definite symmetric matrices. Harmonic functions are
those of growth at most k relative to the Riemannian distance from 0.
-/

open Filter Topology MeasureTheory Set

namespace ReaderC

noncomputable section

/-- Coordinate space R^n (Euclidean structure written out by hand where needed). -/
abbrev Rn (n : ℕ) := Fin n → ℝ

/-- Partial derivative of f in coordinate l at x (fderiv along the basis vector). -/
def partialD {n : ℕ} (f : Rn n → ℝ) (l : Fin n) (x : Rn n) : ℝ :=
  fderiv ℝ f x (Pi.single l 1)

/-- A smooth Riemannian metric on R^n in the global chart: a smooth field of
symmetric positive definite matrices g(x), with g(x)_{ij} the entries. -/
structure MetricData (n : ℕ) where
  g : Rn n → Matrix (Fin n) (Fin n) ℝ
  smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => g x i j)
  symm : ∀ x, Matrix.transpose (g x) = g x
  posDef : ∀ x, (g x).PosDef

/-- Christoffel symbols Gamma^k_{ij}(x) = 1/2 g^{kl}(d_i g_{jl} + d_j g_{il} - d_l g_{ij}). -/
def christoffel {n : ℕ} (G : MetricData n) (k i j : Fin n) (x : Rn n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (G.g x)⁻¹ k l *
    (partialD (fun y => G.g y j l) i x + partialD (fun y => G.g y i l) j x
      - partialD (fun y => G.g y i j) l x)

/-- Ricci tensor, with R_{ij} = d_k Gamma^k_{ij} - d_j Gamma^k_{ik}
+ Gamma^k_{kl} Gamma^l_{ij} - Gamma^k_{jl} Gamma^l_{ik}. This is the usual
convention in which the round sphere has positive Ricci curvature. -/
def ricci {n : ℕ} (G : MetricData n) (i j : Fin n) (x : Rn n) : ℝ :=
  (∑ k, partialD (fun y => christoffel G k i j y) k x)
  - (∑ k, partialD (fun y => christoffel G k i k y) j x)
  + (∑ k, ∑ l, christoffel G k k l x * christoffel G l i j x)
  - (∑ k, ∑ l, christoffel G k j l x * christoffel G l i k x)

/-- Ric >= 0: the quadratic form v ↦ Ric(v, v) is nonnegative at every point. -/
def RicciNonneg {n : ℕ} (G : MetricData n) : Prop :=
  ∀ (x : Rn n) (v : Rn n), 0 ≤ ∑ i, ∑ j, v i * v j * ricci G i j x

/-- Laplace–Beltrami operator in divergence form,
Delta_g u = (1/sqrt det g) d_i (sqrt det g g^{ij} d_j u). Harmonic: Delta_g u = 0.
Here u is required to be smooth (see harmSpace). -/
def IsHarmonic {n : ℕ} (G : MetricData n) (u : Rn n → ℝ) : Prop :=
  ∀ x : Rn n,
    (1 / Real.sqrt ((G.g x).det)) *
      ∑ i, partialD (fun y => Real.sqrt ((G.g y).det) *
        ∑ j, (G.g y)⁻¹ i j * partialD u j y) i x = 0

/-- Speed of a tangent vector v at x: sqrt(v^T g(x) v), nonnegative since g(x) is positive
definite. -/
def speed {n : ℕ} (G : MetricData n) (x v : Rn n) : ℝ :=
  Real.sqrt (dotProduct v (Matrix.mulVec (G.g x) v))

/-- Length of a C^1 curve gamma : R -> R^n on the parameter interval [0, 1]. -/
def curveLength {n : ℕ} (G : MetricData n) (γ : ℝ → Rn n) : ℝ :=
  ∫ t in (0 : ℝ)..1, speed G (γ t) (deriv γ t)

/-- C^1 curves from x to y, parametrized on [0, 1] (globally C^1 on R). -/
def curveSet {n : ℕ} (x y : Rn n) : Set (ℝ → Rn n) :=
  {γ | ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y}

/-- Riemannian distance d_g(x, y) = infimum of lengths of C^1 curves from x to y.
The set of lengths is nonempty (a C^1 path exists, e.g. the affine segment) and
bounded below by 0 (lengths are integrals of nonnegative continuous functions), so
sInf is not junk. -/
def dG {n : ℕ} (G : MetricData n) (x y : Rn n) : ℝ :=
  sInf (curveLength G '' curveSet x y)

/-- Completeness of (R^n, d_g): every d_g-Cauchy sequence converges. -/
def IsCompleteRiem {n : ℕ} (G : MetricData n) : Prop :=
  ∀ x : ℕ → Rn n,
    (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, dG G (x m) (x k) < ε) →
      ∃ y : Rn n, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, dG G (x m) y < ε

/-- Volume of the Euclidean unit ball in R^n, omega_n. -/
def omegaN (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Riemannian volume of the d_g-ball of radius R about 0, as an extended
nonnegative real (so an infinite value is not turned into 0). -/
def ballVol {n : ℕ} (G : MetricData n) (R : ℝ) : ENNReal :=
  ∫⁻ x in {y : Rn n | dG G 0 y < R}, ENNReal.ofReal (Real.sqrt ((G.g x).det))

/-- Asymptotic volume ratio strictly between 0 and 1. The balls have finite
volume for every R > 0, and the limit of vol / (omega_n R^n) exists (it is
required to exist, as the printed lim presupposes), with 0 < L < 1. -/
def AVRBetween {n : ℕ} (G : MetricData n) : Prop :=
  (∀ R > (0 : ℝ), ballVol G R ≠ ⊤) ∧
    ∃ L : ℝ,
      Tendsto (fun R : ℝ => (ballVol G R).toReal / (omegaN n * R ^ n)) atTop (𝓝 L) ∧
      0 < L ∧ L < 1

/-- Euclidean near the origin: g(x) is the identity for |x| < r (Euclidean norm
written as the sum of squares, since the sup norm on Rn is not wanted). -/
def EuclNear {n : ℕ} (G : MetricData n) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : Rn n, ∑ i, (x i) ^ 2 < r ^ 2 → G.g x = 1

/-- The space H_k of harmonic functions of growth at most k about the base point 0:
smooth, harmonic, and |u(x)| <= C_u (1 + d_g(0, x))^k for some C_u. -/
def harmSpace {n : ℕ} (G : MetricData n) (k : ℕ) : Set (Rn n → ℝ) :=
  {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ IsHarmonic G u ∧
    ∃ C : ℝ, ∀ x : Rn n, |u x| ≤ C * (1 + dG G 0 x) ^ k}

/-- "Dimension greater than N" for a real vector space S of functions: there
are N + 1 linearly independent elements of S. This is correct even if the
dimension is infinite (no finrank junk value 0). -/
def DimGreaterThan {n : ℕ} (S : Set (Rn n → ℝ)) (N : ℕ) : Prop :=
  ∃ f : Fin (N + 1) → (Rn n → ℝ), (∀ i, f i ∈ S) ∧ LinearIndependent ℝ f

/-- "Dimension equals N": a family of N linearly independent functions whose
span is exactly S (S is a subspace, so this says dim S = N with no junk). -/
def HasDimension {n : ℕ} (S : Set (Rn n → ℝ)) (N : ℕ) : Prop :=
  ∃ b : Fin N → (Rn n → ℝ), LinearIndependent ℝ b ∧
    (Submodule.span ℝ (Set.range b) : Set (Rn n → ℝ)) = S

/-- Euclidean count h_k(R^n, g_E) from eq:euclidean-comparator. Subtractions are
safe for n >= 1 and k >= 1. -/
def eucCount (n k : ℕ) : ℕ :=
  Nat.choose (n + k - 1) k + Nat.choose (n + k - 2) (k - 1)

/-- The Euclidean metric as a MetricData: g = identity matrix everywhere. -/
def eucMetric (n : ℕ) : MetricData n where
  g := fun _ => 1
  smooth := by
    intro i j
    exact contDiff_const
  symm := by
    intro x
    simp
  posDef := by
    intro x
    exact Matrix.PosDef.one

/-- Euclidean comparator (eq:euclidean-comparator) as printed, for Euclidean space:
the space of harmonic functions of growth at most k has dimension
binom(n+k-1, k) + binom(n+k-2, k-1). -/
theorem reader_euclid_comparator (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HasDimension (harmSpace (eucMetric n) k) (eucCount n k) := sorry

/-- Theorem thm:main: there exist an even n >= 8, an integer k >= 2, and a
complete smooth metric g on R^n with Ric >= 0, Euclidean near the origin, the
asymptotic volume ratio strictly between 0 and 1, and h_k(R^n, g) greater than
the Euclidean count. -/
theorem reader_main :
    ∃ (n k : ℕ) (G : MetricData n), Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧
      IsCompleteRiem G ∧ RicciNonneg G ∧ EuclNear G ∧ AVRBetween G ∧
      DimGreaterThan (harmSpace G k) (eucCount n k) := sorry

/-- The sentence "The choices n = 16 and k = 50000 are permitted", the same
statement with those values. -/
theorem reader_n16_k50000 :
    ∃ G : MetricData 16, IsCompleteRiem G ∧ RicciNonneg G ∧ EuclNear G ∧
      AVRBetween G ∧ DimGreaterThan (harmSpace G 50000) (eucCount 16 50000) := sorry

/-- The abstract's first sentence: for some even n >= 8 and integer k >= 2, a complete
smooth metric on R^n with nonnegative Ricci curvature whose space of harmonic
functions of pointwise polynomial growth at most k has dimension larger than the
Euclidean harmonic-polynomial dimension. The abstract's remaining sentence
(Euclidean near the origin, the volume-ratio bounds, nonunique tangent cones) is
covered by thm:main except the tangent-cone clause, which is not written. -/
theorem reader_abstract :
    ∃ (n k : ℕ) (G : MetricData n), Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧
      IsCompleteRiem G ∧ RicciNonneg G ∧
      DimGreaterThan (harmSpace G k) (eucCount n k) := sorry

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O136)

1. Smooth metric. Written as a field g : R^n -> Matrix (Fin n) (Fin n) R with each
   entry smooth (ContDiff with order infinity, written as (⊤ : ℕ∞)), symmetric, and
   positive definite at each point. This is one global chart, as the brief says.
   Mathlib has no matrix normed-space instance used here, so smoothness is entrywise.

2. Christoffel symbols and Ricci. Gamma^k_{ij} uses the inverse matrix (g x)⁻¹ and
   coordinate partials via fderiv along Pi.single l 1. Since g is smooth, these
   partials are genuine derivatives (no non-differentiable fderiv junk). Ricci uses
   the standard formula R_{ij} = d_k Gamma^k_{ij} - d_j Gamma^k_{ik}
   + Gamma^k_{kl} Gamma^l_{ij} - Gamma^k_{jl} Gamma^l_{ik}. This convention gives
   positive Ricci on the round sphere. Ric >= 0 is the quadratic form in v
   nonnegative at every point.

3. Laplace–Beltrami. Written in divergence form (1/sqrt det g) d_i(sqrt det g g^{ij} d_j u),
   which equals the usual g^{ij} d_i d_j u - g^{ij} Gamma^k_{ij} d_k u for smooth u.
   The identity of the two forms is a theorem not proved here; the divergence form is
   used because it needs only first derivatives. Harmonic means this vanishes at each x.
   Harmonic functions are required to be C^infinity (harmSpace), so the derivatives
   used are genuine.

4. Riemannian distance. d_g(x, y) = sInf over C^1 curves gamma : R -> R^n with
   gamma 0 = x and gamma 1 = y of the length integral over [0, 1] of
   sqrt(gamma'^T g gamma'). "Curves" are C^1 on R, not piecewise C^1 (a
   restriction; piecewise C^1 curves give the same distance, but this is not
   proved). The set of lengths is nonempty and bounded below by 0, so sInf is not
   junk. Symmetry and triangle inequality are not stated.

5. Completeness. Stated as: every d_g-Cauchy sequence converges (IsCompleteRiem),
   which is completeness of the metric space (R^n, d_g) when d_g is a metric. The
   metric space instance is not built; the Cauchy formulation avoids that.

6. Volume of the d_g-ball. ballVol is a lintegral (values in ENNReal, so an infinite
   volume is ⊤ and not replaced by 0) of sqrt(det g) over {y | d_g(0, y) < R}, with
   the coordinate Lebesgue measure. The ball is over the coordinate space, so the
   Riemannian volume density sqrt(det g) is used.
   omegaN n is the Lebesgue volume of the Euclidean unit ball in EuclideanSpace.

7. Asymptotic volume ratio. AVRBetween requires (a) every d_g-ball of positive radius
   has finite volume (so the toReal ratio is not junk), and (b) the limit L of
   vol(B_g(0,R)) / (omega_n R^n) as R -> infinity exists, with 0 < L < 1. The
   existence of the limit is required, as the printed "lim" presupposes. Without (a)
   the toReal of ⊤ would be 0, hence the separate clause.

8. Euclidean near the origin. g(x) = identity for all x with sum of squares < r^2
   for some r > 0. The norm is the Euclidean one written as a sum of squares (not the
   sup norm on Fin n -> R).

9. H_k. The set harmSpace G k is smooth harmonic u with |u(x)| <= C (1 + d_g(0,x))^k
   for some C. Base point o = 0. k is a natural number (integer growth exponent).
   The growth exponent is a natural number power (1 + d)^k, no real-power junk.

10. "Dimension greater than N." DimGreaterThan: there are N + 1 linearly independent
    elements in H_k. This is the right reading of "dimension greater than N" also when
    the dimension is infinite. The exact dimension (eq:euclidean-comparator) is
    HasDimension: a basis of N elements whose span equals H_k as a set (H_k is a
    subspace, so this is an equality of dimension, not a junk finrank).

11. eq:euclidean-comparator uses eucCount n k = binom(n+k-1, k) + binom(n+k-2, k-1). For
    n >= 1 and k >= 1 the natural subtraction is safe. The Euclidean theorem is stated
    for those n and k. The statement is not proved.

12. Theorem thm:main: existential over n, k and G, with Even n, 8 <= n, 2 <= k, complete,
    Ric >= 0, Euclidean near 0, the volume ratio conditions, and the dimension
    greater than eucCount n k. The printed Euclidean comparator is the right side.

13. n = 16, k = 50000: "permitted" is read as the same existence statement with those
    values, including all listed properties.

14. Abstract sentence. Read as the first sentence of the abstract (existence of the complete
    smooth Ricci-nonnegative metric with dimension larger than the Euclidean count). The
    remaining clauses of the abstract (Euclidean near origin, volume ratio in (0,1),
    nonunique tangent cones) are not formalized as a separate theorem; the tangent cone
    clause is not written at all (no tangent cone notion is in the excerpt).

15. Not written: the Yau and Li-Tam citations and the sentence about Yau's questions.
-/

end WrapC
