import Mathlib

/-!
# Reader C, target O, item O110 (complete Crouzeix; two papers)

Written only from the excerpts named in the brief:
`crouzeix/sources/direct.tex` (abstract, introduction, Theorem thm:main with eq:main and the
sharpness sentence) and `crouzeix/sources/complete.tex` (abstract, Corollary cor:polynomial,
Corollary cor:hilbert).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace ReaderC

/-! ## Matrix side -/

/-- Numerical range of a matrix: `W(A) = {u* A u : u ∈ ℂⁿ, u* u = 1}`. -/
def numRangeMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : Fin n → ℂ, dotProduct (star u) u = 1 ∧ dotProduct (star u) (A.mulVec u) = z}

/-- Matrix-valued polynomial evaluation `P(z) = Σ_{k=0}^{d} z^k B_k` with `B_k ∈ M_m(ℂ)`;
`B` is a sequence and only indices `k ≤ d` are used. -/
def matPolyEval {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ k ∈ Finset.range (d + 1), z ^ k • B k

/-- `P[A] = Σ_{k=0}^{d} A^k ⊗ B_k` (Kronecker product, base factor first), an element of
`M_{nm}(ℂ)` indexed by `Fin n × Fin m`. -/
def kronPolyMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : ℕ → Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k ∈ Finset.range (d + 1), Matrix.kronecker (A ^ k) (B k)

/-- The complete Crouzeix conjecture, matrix form: the constant two works uniformly in the
base dimension `n`, the coefficient dimension `m` and the degree `d`, with the maximum of
`‖P(z)‖` over `W(A)`. The sup is over the set `W(A)` in `ENNReal`, so there is no junk
value: the set is nonempty and compact for `n ≥ 1` and the sup is attained. -/
def CompleteCrouzeixConjecture : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
      ENNReal.ofReal ‖kronPolyMat A d B‖ ≤
        2 * ⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖

/-- Matrix form of eq:main (direct paper, Theorem thm:main): `‖P[A]‖ ≤ 2 max_{z∈W(A)} ‖P(z)‖`
for all positive `n, m`, every `A ∈ M_n(ℂ)`, every `d ∈ ℕ` and every polynomial. -/
theorem reading_direct_eq_main :
    ∀ (n m d : ℕ), 0 < n → 0 < m →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        ENNReal.ofReal ‖kronPolyMat A d B‖ ≤
          2 * ⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- Sharpness in thm:main: "the constant two cannot be decreased uniformly over n, m, d".
For every `c < 2` (and `c ≥ 0`) there are `n, m, d, A, B` with `n, m > 0` violating the
inequality with `c` in place of `2`. -/
theorem reading_direct_two_sharp :
    ∀ c : ℝ, 0 ≤ c → c < 2 →
      ∃ (n m d : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        0 < n ∧ 0 < m ∧
          ENNReal.ofReal c * (⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖) <
            ENNReal.ofReal ‖kronPolyMat A d B‖ := by
  sorry

/-- Corollary cor:polynomial, first sentence: the matrix inequality with constant two,
independent of the matrix sizes and the degree. -/
theorem reading_complete_cor_polynomial_ineq :
    ∀ (n m d : ℕ), 0 < n → 0 < m →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        ENNReal.ofReal ‖kronPolyMat A d B‖ ≤
          2 * ⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- Corollary cor:polynomial, second sentence: no smaller constant holds uniformly. -/
theorem reading_complete_cor_polynomial_sharp :
    ∀ c : ℝ, 0 ≤ c → c < 2 →
      ∃ (n m d : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        0 < n ∧ 0 < m ∧
          ENNReal.ofReal c * (⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖) <
            ENNReal.ofReal ‖kronPolyMat A d B‖ := by
  sorry

/-- `W(A)` is compact for a matrix (a finite-dimensional fact used for the max). -/
theorem reading_numRangeMat_compact :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), IsCompact (numRangeMat A) := by
  sorry

/-- `W(A)` is convex for a matrix (Toeplitz–Hausdorff). -/
theorem reading_numRangeMat_convex :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), Convex ℝ (numRangeMat A) := by
  sorry

/-- `W(A)` contains the spectrum of a matrix. -/
theorem reading_numRangeMat_contains_spectrum :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), spectrum ℂ A ⊆ numRangeMat A := by
  sorry

/-! ## Bounded operators on a complex Hilbert space -/

/-- Numerical range of a bounded operator: `{⟨x, A x⟩ : ‖x‖ = 1}`. -/
def hilbNumRange {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (A x) = z}

/-- Euclidean norm on `H ⊗ ℂ^m`, modeled as `H^m = (Fin m → H)` with `‖x‖² = Σ_i ‖x_i‖²`. -/
noncomputable def hilbTensorNorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (x : Fin m → H) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- The operator `P[A] = Σ_k A^k ⊗ B_k` on `H ⊗ ℂ^m = H^m`, as a plain function:
`(P[A] x)_i = Σ_{k ≤ d} Σ_j (B_k)_{ij} A^k x_j`. -/
noncomputable def hilbKronEval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m : ℕ} (A : H →L[ℂ] H) (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    (Fin m → H) → (Fin m → H) :=
  fun x i => ∑ k ∈ Finset.range (d + 1), ∑ j : Fin m, (B k i j) • ((A ^ k) (x j))

/-- Operator norm of a map on `H^m`, as an `ENNReal` supremum over the unit ball
`{x : ‖x‖ ≤ 1}`. The `ENNReal` value is `⊤` for unbounded maps (no junk value); for the
bounded `P[A]` it is the operator norm. -/
noncomputable def hilbOpNorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (T : (Fin m → H) → (Fin m → H)) : ENNReal :=
  ⨆ x : Fin m → H, ⨆ (_ : hilbTensorNorm x ≤ 1), ENNReal.ofReal (hilbTensorNorm (T x))

/-- Hilbert form of eq:hilbert-polynomial, sup over `W(A)`: for a nonzero complex Hilbert space
`H` (no separability), `‖P[A]‖ ≤ 2 sup_{z ∈ W(A)} ‖P(z)‖`. -/
theorem reading_hilb_poly_sup_W :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (m d : ℕ), 0 < m → ∀ (A : H →L[ℂ] H) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        hilbOpNorm (hilbKronEval A d B) ≤
          2 * ⨆ z ∈ hilbNumRange A, ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- The same inequality with the maximum over the closure `K = closure W(A)`:
`sup over W(A) = sup over K` (since `z ↦ ‖P(z)‖` is continuous). -/
theorem reading_hilb_poly_max_K :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (m d : ℕ), 0 < m → ∀ (A : H →L[ℂ] H) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        hilbOpNorm (hilbKronEval A d B) ≤
          2 * ⨆ z ∈ closure (hilbNumRange A), ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- The equality of the two suprema used in eq:hilbert-polynomial. -/
theorem reading_hilb_sup_W_eq_sup_K :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (m d : ℕ) (A : H →L[ℂ] H) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        (⨆ z ∈ hilbNumRange A, ENNReal.ofReal ‖matPolyEval d B z‖) =
          ⨆ z ∈ closure (hilbNumRange A), ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- `K = closure W(A)` is compact (it is a closed bounded subset of `ℂ`). -/
theorem reading_hilb_K_compact :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : H →L[ℂ] H), IsCompact (closure (hilbNumRange A)) := by
  sorry

/-- `K` is convex (Toeplitz–Hausdorff in the Hilbert setting). -/
theorem reading_hilb_K_convex :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : H →L[ℂ] H), Convex ℝ (closure (hilbNumRange A)) := by
  sorry

/-- `K` contains `spec(A)`. -/
theorem reading_hilb_K_contains_spectrum :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : H →L[ℂ] H), spectrum ℂ A ⊆ closure (hilbNumRange A) := by
  sorry

/-- The abstract of the direct paper, first sentence, as a theorem: a direct proof of the
sharp constant-two inequality in all finite base and coefficient dimensions. -/
theorem reading_direct_abstract_1 :
    ∀ (n m d : ℕ), 0 < n → 0 < m →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
        ENNReal.ofReal ‖kronPolyMat A d B‖ ≤
          2 * ⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖ := by
  sorry

/-- The abstract of the direct paper, second sentence: the complete Crouzeix conjecture in
its matrix formulation is resolved. -/
theorem reading_direct_abstract_2 : CompleteCrouzeixConjecture := by
  sorry

/-! ## Comment block: ambiguities and choices

Matrix side:
* `W(A)` uses `dotProduct (star u) u = 1` for `u* u = 1` and `dotProduct (star u) (A.mulVec u)`
  for `u* A u`. It is a `Set ℂ`, so `sSup`/`iSup` are over `ENNReal` values only.
* `P(z) = Σ_{k≤d} z^k B_k` is `matPolyEval`; the sequence `B : ℕ → M_m(ℂ)` is used only up
  to index `d`, so the value of `B k` for `k > d` is irrelevant.
* `P[A] = Σ A^k ⊗ B_k` is `kronPolyMat` via `Matrix.kronecker` with the base factor first:
  `Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ`. The matrix operator norm is the Mathlib scoped
  `Matrix.Norms.L2Operator` instance (the Euclidean operator norm), opened at the top.
* Max over `W(A)`: `⨆ z ∈ numRangeMat A, ENNReal.ofReal ‖matPolyEval d B z‖` in `ENNReal`.
  The sup over an empty set is `0` in `ENNReal` and the sup over an unbounded set would be `⊤`,
  so no junk value is produced; for `n ≥ 1` the set is nonempty and compact, so it is a max.
* The inequality is written `ENNReal.ofReal ‖P[A]‖ ≤ 2 * sup`, the factor `2` in `ENNReal`.
* The sharpness theorem: for every `c` with `0 ≤ c < 2` there exist `n, m, d, A, B` with
  `n, m > 0` violating the inequality with `c`. "Cannot be decreased uniformly over n, m, d"
  is read this way, with existential quantifiers over `n, m, d, A, B`.
* Complete Crouzeix conjecture: `CompleteCrouzeixConjecture`, with constant two, all `n, m > 0`,
  every `d`, all `A` and all polynomials; the abstract's "points or line segments" case is
  included in the same quantifier (no separate statement).

Hilbert side:
* `H` is a complex inner product space, complete, with `[Nontrivial H]` for `H ≠ {0}`; no
  separability is assumed. The brief asks for `H ≠ {0}` for the corollary; the paper's
  empty-numerical-range convention (`sup = 0` on the zero space) is therefore not used.
* `hilbNumRange A = {⟨x, A x⟩ : ‖x‖ = 1}`, with `inner ℂ x (A x)` (the Mathlib convention is
  linear in the second argument, so `⟨x, A x⟩` is conjugate-linear in `x`, as in the text).
* `K = closure W(A)` is a subset of `ℂ`, which is finite-dimensional; so compactness of `K`
  holds for every bounded `A`, with no separability.
* The tensor `H ⊗ ℂ^m` is not built as a Hilbert tensor product: it is modeled as `Fin m → H`
  with the Euclidean norm `hilbTensorNorm` (`‖x‖² = Σ_i ‖x_i‖²`). This is the standard
  identification `H ⊗ ℂ^m ≅ H^m` under the base-first convention `(A ⊗ B)(x ⊗ e_j) = A x ⊗ B e_j`.
* `P[A]` is the function `hilbKronEval`, whose `i`-th component is `Σ_k Σ_j (B_k)_{ij} A^k x_j`.
  The operator norm `hilbOpNorm` is the `ENNReal` sup over the unit ball. It is `⊤`
  for unbounded maps, so no junk value arises.
* The sup over `W(A)` is an `ENNReal` supremum; it is over a bounded set in `ℂ`.
* Holomorphic extension (eq:hilbert-holomorphic) and the rational extension are NOT formalized:
  they need the holomorphic (or rational) functional calculus for `A` on a Hilbert space,
  which Mathlib does not provide in a usable form here (`cfc` is continuous-only and returns
  junk when the function is not continuous on the spectrum). The "complete 2-spectral set"
  assertion is therefore not stated.
* The Hilbert optimality of the constant two (the text says it is optimal "uniformly over all
  these choices") is not stated as a separate theorem: quantifying `∃ H` over Hilbert spaces with
  instance binders is awkward in this statement; the matrix sharpness theorem covers finite
  base dimension only.
* The abstract's second sentence is `reading_direct_abstract_2 : CompleteCrouzeixConjecture`.
  The complete paper's abstract, "No separability assumption is needed" and the
  Hilbert-corollary `K is complete 2-spectral set` and the boundary/conformal-disk statements
  about bounded convex domains are NOT stated.
* The numerical range is convex and compact for matrices; the statements are present.
-/

end ReaderC
