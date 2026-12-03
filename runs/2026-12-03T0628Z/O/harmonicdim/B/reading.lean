import Mathlib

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
