import Mathlib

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
