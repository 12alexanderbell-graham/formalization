import Mathlib

/-! Target O, run 2026-12-02T1228Z: readers A, B, C of crouzeix, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1228Z/O/crouzeix/A/reading.lean

/-!
# Blind reading A of O110: the complete Crouzeix conjecture

Two sources.

* The direct paper: the numerical range of a square complex matrix, matrix-valued
  polynomials evaluated base first, and its Theorem `thm:main` (the inequality `eq:main` and
  the optimality of the constant two).
* The complete paper: the matrix corollary `cor:polynomial`, the Hilbert-space corollary
  `cor:hilbert`, and the first two sentences of the abstract.

Ambiguities and choices are listed in the comment block at the end of the file.
-/

open Filter Topology
open scoped InnerProductSpace Matrix

namespace ReaderA

/-! ## Matrices -/

/-- The numerical range `W(A) = {u* A u : u ∈ ℂⁿ, u* u = 1}` of `A ∈ M_n(ℂ)`. -/
def numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ z = star u ⬝ᵥ (A *ᵥ u)}

/-- The operator norm of a square matrix for the Euclidean norm, as the operator norm of the
corresponding continuous linear map on `EuclideanSpace ℂ ι`. -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖

/-- The value `P(z) = ∑_{k=0}^d B_k z^k ∈ M_m(ℂ)` of a matrix-valued polynomial with
coefficients `B k` (only `k ≤ d` are used). -/
noncomputable def polyVal {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ k ∈ Finset.range (d + 1), z ^ k • B k

/-- `P[A] = ∑_{k=0}^d A^k ⊗ B_k`, Kronecker product with the base `ℂⁿ` as first factor; the
index type `Fin n × Fin m` is the basis `e_i ⊗ e_j` of `ℂⁿ ⊗ ℂᵐ`. -/
noncomputable def polyEvalMat {n m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k ∈ Finset.range (d + 1), Matrix.kronecker (A ^ k) (B k)

/-- The complete Crouzeix conjecture, matrix formulation: for all positive `n, m`, all
`A ∈ M_n(ℂ)`, all `d` and all `B_0, …, B_d ∈ M_m(ℂ)`, the maximum of `‖P(z)‖` over `W(A)` is
attained at some `z₀ ∈ W(A)` and `‖P[A]‖ ≤ 2 ‖P(z₀)‖`. -/
def CompleteCrouzeixMatrix : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
    ∃ z₀ ∈ numRange A, (∀ z ∈ numRange A, opNorm (polyVal d B z) ≤ opNorm (polyVal d B z₀)) ∧
      opNorm (polyEvalMat d B A) ≤ 2 * opNorm (polyVal d B z₀)

/-- Direct paper, Theorem `thm:main`, inequality `eq:main` (with the maximum attained). -/
theorem reading_direct_main (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    ∃ z₀ ∈ numRange A, (∀ z ∈ numRange A, opNorm (polyVal d B z) ≤ opNorm (polyVal d B z₀)) ∧
      opNorm (polyEvalMat d B A) ≤ 2 * opNorm (polyVal d B z₀) := sorry

/-- Direct paper, Theorem `thm:main`: the constant two cannot be decreased uniformly over
`n, m, d`. For `c < 2` there is a choice with `‖P[A]‖ > c · max_{W(A)} ‖P‖`; since the
maximum is attained on `W(A)`, this is `c ‖P(z)‖ < ‖P[A]‖` for every `z ∈ W(A)`. -/
theorem reading_direct_optimal (c : ℝ) (hc : c < 2) :
    ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧ ∃ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
      ∀ z ∈ numRange A, c * opNorm (polyVal d B z) < opNorm (polyEvalMat d B A) := sorry

/-- Direct paper: the theorem resolves the complete Crouzeix conjecture in its matrix
formulation. -/
theorem reading_direct_resolves : CompleteCrouzeixMatrix := sorry

/-- Complete paper, Corollary `cor:polynomial`, first sentence and the independence of the
constant from `n, m, d`. -/
theorem reading_cor_polynomial_ineq (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    ∃ z₀ ∈ numRange A, (∀ z ∈ numRange A, opNorm (polyVal d B z) ≤ opNorm (polyVal d B z₀)) ∧
      opNorm (∑ j ∈ Finset.range (d + 1), Matrix.kronecker (A ^ j) (B j))
        ≤ 2 * opNorm (polyVal d B z₀) := sorry

/-- Complete paper, Corollary `cor:polynomial`, last sentence: no smaller constant holds
uniformly. -/
theorem reading_cor_polynomial_optimal (c : ℝ) (hc : c < 2) :
    ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧ ∃ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
      ∀ z ∈ numRange A, c * opNorm (polyVal d B z) < opNorm (polyEvalMat d B A) := sorry

/-! ## Bounded operators on a complex Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `W(A) = {⟪x, A x⟫ : ‖x‖ = 1}`. -/
def numRangeOp (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ z = ⟪x, A x⟫_ℂ}

/-- `T ⊗ C` on `H ⊗ ℂᵐ`, realized as the Hilbert direct sum `PiLp 2 (Fin m → H)` (`m`
copies of `H`, `ℓ²` norm): the `j`-th component of `(T ⊗ C) x` is `∑_l C_{jl} T (x_l)`. -/
noncomputable def tensorOp {m : ℕ} (T : H →L[ℂ] H) (C : Matrix (Fin m) (Fin m) ℂ) :
    PiLp 2 (fun _ : Fin m => H) →L[ℂ] PiLp 2 (fun _ : Fin m => H) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm :
      (Fin m → H) →L[ℂ] PiLp 2 (fun _ : Fin m => H)).comp
    ((ContinuousLinearMap.pi fun j : Fin m =>
        ∑ l : Fin m, C j l • T.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => H) l)).comp
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)) :
        PiLp 2 (fun _ : Fin m => H) →L[ℂ] (Fin m → H)))

/-- `P[A] = ∑_{k=0}^d A^k ⊗ B_k` on `H ⊗ ℂᵐ`. -/
noncomputable def polyEvalOp {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : H →L[ℂ] H) : PiLp 2 (fun _ : Fin m => H) →L[ℂ] PiLp 2 (fun _ : Fin m => H) :=
  ∑ k ∈ Finset.range (d + 1), tensorOp (A ^ k) (B k)

/-- The set `{‖P(z)‖ : z ∈ S}`. -/
def normValues {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (S : Set ℂ) : Set ℝ :=
  {r | ∃ z ∈ S, r = opNorm (polyVal d B z)}

end Hilbert

/-- The complete Crouzeix conjecture, Hilbert-space formulation (Hilbert spaces in `Type`):
for every nonzero complex Hilbert space `H`, `A ∈ B(H)`, positive `m`, `d` and `B_k`, the
supremum `s` of `‖P(z)‖` over `W(A)` exists and `‖P[A]‖ ≤ 2 s`. -/
def CompleteCrouzeixHilbert : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (A : H →L[ℂ] H) (m : ℕ), 0 < m → ∀ (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ),
    ∃ s : ℝ, IsLUB (normValues d B (numRangeOp A)) s ∧ ‖polyEvalOp d B A‖ ≤ 2 * s

section HilbertTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Corollary `cor:hilbert`: for `H ≠ {0}`, `K = closure W(A)` is compact, convex, and
contains the spectrum of `A`. -/
theorem reading_hilbert_K [Nontrivial H] (A : H →L[ℂ] H) :
    IsCompact (closure (numRangeOp A)) ∧ Convex ℝ (closure (numRangeOp A)) ∧
      spectrum ℂ A ⊆ closure (numRangeOp A) := sorry

/-- Corollary `cor:hilbert`, `eq:hilbert-polynomial`: for `H ≠ {0}`, the supremum of `‖P(z)‖`
over `W(A)` equals the maximum over `K = closure W(A)` (attained at `z₀ ∈ K`), and
`‖P[A]‖ ≤ 2 ‖P(z₀)‖`. -/
theorem reading_hilbert_polynomial [Nontrivial H] (A : H →L[ℂ] H) (m : ℕ) (hm : 0 < m)
    (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    ∃ z₀ ∈ closure (numRangeOp A),
      (∀ z ∈ closure (numRangeOp A), opNorm (polyVal d B z) ≤ opNorm (polyVal d B z₀)) ∧
      IsLUB (normValues d B (numRangeOp A)) (opNorm (polyVal d B z₀)) ∧
      ‖polyEvalOp d B A‖ ≤ 2 * opNorm (polyVal d B z₀) := sorry

/-- Corollary `cor:hilbert`, special case of `eq:hilbert-holomorphic` that can be stated
without a holomorphic functional calculus: `F(z) = ∑_k B_k z^k` a matrix power series that
converges absolutely on a disk of radius `r > ‖A‖` (a neighborhood of `K`, which lies in the
closed disk of radius `‖A‖`); then `F[A] = ∑_k A^k ⊗ B_k` and
`‖F[A]‖ ≤ 2 max_K ‖F(z)‖`. -/
theorem reading_hilbert_holomorphic_powerSeries [Nontrivial H] (A : H →L[ℂ] H) (m : ℕ)
    (hm : 0 < m) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (r : ℝ) (hr : ‖A‖ < r)
    (hsum : Summable fun k : ℕ => opNorm (B k) * r ^ k) :
    ∃ z₀ ∈ closure (numRangeOp A),
      (∀ z ∈ closure (numRangeOp A),
        opNorm (∑' k : ℕ, z ^ k • B k) ≤ opNorm (∑' k : ℕ, z₀ ^ k • B k)) ∧
      ‖∑' k : ℕ, tensorOp (A ^ k) (B k)‖ ≤ 2 * opNorm (∑' k : ℕ, z₀ ^ k • B k) := sorry

/-- Corollary `cor:hilbert`, rational case (`K` a complete `2`-spectral set): a matrix-valued
rational function with poles outside `K`, written with a common scalar denominator as
`F(z) = q(z)⁻¹ P(z)` with `q` a polynomial without zeros on `K`. Its rational functional
calculus is `F[A] = ∑_k (q(A)⁻¹ A^k) ⊗ B_k`, where `R` is the inverse of `q(A)`; then
`‖F[A]‖ ≤ 2 max_K ‖F(z)‖`. -/
theorem reading_hilbert_rational [Nontrivial H] (A : H →L[ℂ] H) (m : ℕ) (hm : 0 < m)
    (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (q : Polynomial ℂ)
    (hq : ∀ z ∈ closure (numRangeOp A), q.eval z ≠ 0)
    (R : H →L[ℂ] H) (hR1 : R * Polynomial.aeval A q = 1) (hR2 : Polynomial.aeval A q * R = 1) :
    ∃ z₀ ∈ closure (numRangeOp A),
      (∀ z ∈ closure (numRangeOp A),
        opNorm ((q.eval z)⁻¹ • polyVal d B z) ≤ opNorm ((q.eval z₀)⁻¹ • polyVal d B z₀)) ∧
      ‖∑ k ∈ Finset.range (d + 1), tensorOp (R * A ^ k) (B k)‖
        ≤ 2 * opNorm ((q.eval z₀)⁻¹ • polyVal d B z₀) := sorry

/-- Corollary `cor:hilbert`, the case `H = {0}`: every evaluation is the zero operator. -/
theorem reading_hilbert_zero [Subsingleton H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    polyEvalOp d B A = 0 := sorry

end HilbertTheorems

/-- Corollary `cor:hilbert`: the constant two is optimal (already for polynomials, which are
among all the choices). For `c < 2` there are a nonzero Hilbert space, an operator and a
matrix polynomial with `‖P[A]‖ > c · sup_{W(A)} ‖P‖`. -/
theorem reading_hilbert_optimal (c : ℝ) (hc : c < 2) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (A : H →L[ℂ] H) (m : ℕ) (_ : 0 < m) (d : ℕ)
      (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (s : ℝ),
      IsLUB (normValues d B (numRangeOp A)) s ∧ c * s < ‖polyEvalOp d B A‖ := sorry

/-- Complete paper, abstract, first sentence: the complete Crouzeix conjecture is resolved by
the sharp constant-two inequality for every bounded operator on a complex Hilbert space and
every matrix-valued polynomial (in both formulations, with sharpness). -/
theorem reading_complete_abstract_first :
    CompleteCrouzeixHilbert ∧ CompleteCrouzeixMatrix ∧
    ∀ c : ℝ, c < 2 →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (_ : Nontrivial H) (A : H →L[ℂ] H) (m : ℕ) (_ : 0 < m) (d : ℕ)
        (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (s : ℝ),
        IsLUB (normValues d B (numRangeOp A)) s ∧ c * s < ‖polyEvalOp d B A‖ := sorry

/-- Complete paper, abstract, second sentence: no separability assumption is needed; the
inequality holds on every nonzero complex Hilbert space, in any universe. -/
theorem reading_complete_abstract_second
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (A : H →L[ℂ] H) (m : ℕ) (hm : 0 < m) (d : ℕ)
    (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    ∃ s : ℝ, IsLUB (normValues d B (numRangeOp A)) s ∧ ‖polyEvalOp d B A‖ ≤ 2 * s := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

Matrices
* `M_n(ℂ)` is `Matrix (Fin n) (Fin n) ℂ`. `W(A) = {u* A u : u* u = 1}` is written with
  `star u ⬝ᵥ u = 1` and `z = star u ⬝ᵥ (A *ᵥ u)`.
* Polynomial `P(z) = ∑_{k=0}^d B_k z^k`: degree bound `d : ℕ` and coefficients
  `B : ℕ → M_m(ℂ)`, of which only `B 0, …, B d` are used (sums over `Finset.range (d + 1)`).
  `d` is a bound on the degree, not the exact degree, as in the text ("nonnegative integer d").
* Tensor product, base first: `A^k ⊗ B_k` is Mathlib's `Matrix.kronecker (A ^ k) (B k)`, a
  matrix indexed by `Fin n × Fin m`, entries `(A^k)_{i i'} (B_k)_{j j'}`; this is the matrix of
  `A^k ⊗ B_k` on `ℂⁿ ⊗ ℂᵐ` in the basis `e_i ⊗ e_j`.
* Operator norms: `opNorm M = ‖Matrix.toEuclideanCLM M‖`, the operator norm of the
  associated map on `EuclideanSpace ℂ ι`; for `ι = Fin n × Fin m` this space is `ℓ²` on the
  product index set, i.e. the Hilbert tensor product `ℂⁿ ⊗ ℂᵐ`. No global matrix norm
  instance is used.
* `max_{z ∈ W(A)} ‖P(z)‖`: to avoid `sSup` junk, the statement asserts the existence of a
  maximizer `z₀ ∈ W(A)` (`∀ z ∈ W(A), ‖P z‖ ≤ ‖P z₀‖`) and bounds `‖P[A]‖` by `2 ‖P(z₀)‖`.
  `W(A)` is nonempty (`n ≥ 1`) and compact, so the maximum exists; asserting it is part of the
  reading of "max".
* "The constant two cannot be decreased uniformly over n, m, d" (and the corollary's "No
  smaller constant holds uniformly"): for every real `c < 2` there are positive `n, m`, a
  matrix `A`, `d` and `B` with `c ‖P(z)‖ < ‖P[A]‖` for all `z ∈ W(A)`; since the maximum over
  `W(A)` is attained, this is `c · max < ‖P[A]‖`.
* The corollary's displayed equality `‖P[A]‖ = ‖∑ A^j ⊗ B_j‖` is definitional; the second
  sentence (independence of sizes and degree) is the universal quantification.
* The complete Crouzeix conjecture is a `def … : Prop`, in its matrix formulation
  (`CompleteCrouzeixMatrix`, the formulation of the direct paper) and in the Hilbert-space
  formulation (`CompleteCrouzeixHilbert`, the complete paper's). Neither includes
  sharpness; sharpness is separate theorems. The direct paper says the theorem "resolves"
  the matrix formulation, stated as `reading_direct_resolves`.

Hilbert spaces
* Complex Hilbert space: `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`; no
  separability. `H ≠ {0}` is `Nontrivial H`; `H = {0}` is `Subsingleton H`.
* `W(A) = {⟪x, A x⟫ : ‖x‖ = 1}` with Mathlib's inner product, conjugate-linear in the first
  argument, so `⟪x, A x⟫ = x* A x`, consistent with the matrix `u* A u`.
* `H ⊗ ℂᵐ` is realized as `PiLp 2 (fun _ : Fin m => H)` (the `ℓ²` direct sum of `m` copies
  of `H`), which is the Hilbert tensor product with `ℂᵐ` (base first). `T ⊗ C` acts by
  `(x_l)_l ↦ (∑_l C_{jl} T x_l)_j`, built from Mathlib continuous linear maps
  (`ContinuousLinearMap.pi`, `proj`) and transported by `PiLp.continuousLinearEquiv`, so its
  norm is the genuine operator norm on the `ℓ²` sum.
* `sup_{z ∈ W(A)} ‖P(z)‖`: written with `IsLUB` on the set of values, so no `sSup` junk: the
  statement asserts the supremum exists and is the given number. `= max_{z ∈ K} ‖P(z)‖`:
  existence of a maximizer `z₀ ∈ K = closure W(A)` whose value is that least upper bound.
* "K is compact and convex and contains spec(A)": `IsCompact K ∧ Convex ℝ K ∧
  spectrum ℂ A ⊆ K`, for nonzero `H`.
* `H = {0}`: stated as `P[A] = 0` (every evaluation is the zero operator); the convention
  "sup over the empty numerical range is zero" is not encoded otherwise.
* Optimality "uniformly over all these choices": stated for polynomials (the most restrictive
  class, so it implies optimality over the holomorphic and rational classes), over nonzero
  Hilbert spaces in `Type`, positive `m`, `d`, `B`, as `c · sup < ‖P[A]‖` with the supremum
  given by `IsLUB`.
* `eq:hilbert-holomorphic` in general NOT stated: Mathlib has no holomorphic (Riesz-Dunford)
  functional calculus for non-normal elements of a Banach algebra, so `f_ij(A)` for `f_ij`
  holomorphic on an arbitrary open neighbourhood `U` of `K` cannot be written. Stated instead:
  the special case of a matrix power series `∑ B_k z^k` with `∑ ‖B_k‖ r^k` summable for some
  `r > ‖A‖` (then the disk of radius `r` is a neighbourhood of `K`, and the holomorphic
  calculus is the norm-convergent series `∑ A^k ⊗ B_k`). Summability makes the `tsum`s
  genuine (no junk zero): `∑ ‖A^k ⊗ B_k‖ ≤ ∑ ‖A‖^k ‖B_k‖ < ∞`, and `∑ z^k B_k` converges for
  `|z| ≤ ‖A‖`, which contains `K`. The matrix norm `‖B_k‖` in the hypothesis is `opNorm`.
  The general entrywise form `∑ f_ij(A) ⊗ E_ij` is not formalized.
* Rational functions with poles outside `K`: every matrix-valued rational function whose
  entries have poles outside `K` can be written as `q(z)⁻¹ P(z)` with `q` a scalar polynomial
  (product of the reduced denominators) without zeros on `K` and `P` a matrix polynomial; the
  rational functional calculus gives `F[A] = ∑_k (q(A)⁻¹ A^k) ⊗ B_k` (all functions of `A`
  commute). To avoid `Ring.inverse` junk, the inverse of `q(A)` is a hypothesis `R` with
  `R q(A) = q(A) R = 1` (it exists because `spec(A) ⊆ K` and `q` has no zeros on `K`); the
  division `(q z)⁻¹` is only taken at points of `K`, where `q z ≠ 0`.
* Abstract, first sentence: the Hilbert-space and matrix formulations hold, and the constant
  is sharp ("sharp constant-two"). Second sentence ("no separability"): the inequality on an
  arbitrary nonzero complex Hilbert space, universe-polymorphic, with no `SeparableSpace`.
* The Hilbert-space conjecture `def` quantifies over `H : Type` (universe 0).
-/

-- ===== reader B: runs/2026-12-02T1228Z/O/crouzeix/B/reading.lean

open Matrix Filter Topology
open scoped Kronecker

universe u

namespace ReaderB

set_option warn.classDefReducibility false

/-! Reader B, O110: the complete Crouzeix conjecture (direct paper and complete paper). -/

/-! ## Matrices -/

section Mat

/-- The operator norm of a square complex matrix for the Euclidean (l2) norms on both sides, i.e.
the norm of the associated continuous linear map of `EuclideanSpace ℂ ι`. -/
noncomputable def opn {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖

/-- `W(A) = {u* A u : u*u = 1}`. -/
def numRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ z = star u ⬝ᵥ (A *ᵥ u)}

/-- `P(z) = ∑_{k ≤ d} z^k B_k` for the coefficient list `B : Fin (d+1) → M_m(ℂ)`. -/
def polyAt {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

/-- `P[A] = ∑_k A^k ⊗ B_k`, Kronecker product with the base `A` first: rows and columns are indexed
by `Fin n × Fin m`, base index first. -/
def polyOp {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ B k

/-- `M` is the maximum of `F` over the set `S`: attained, and an upper bound.  This replaces
`sSup`/`max` (which have junk values on empty or unbounded sets) by a relation. -/
def MaxValue (S : Set ℂ) (F : ℂ → ℝ) (M : ℝ) : Prop :=
  (∃ z ∈ S, F z = M) ∧ ∀ z ∈ S, F z ≤ M

/-- The complete Crouzeix conjecture, matrix formulation: constant two, uniformly in `n`, `m`, `d`. -/
def CompleteCrouzeixConjecture : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
    MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ 2 * M

/-- "The constant two cannot be decreased uniformly over `n, m, d`": for every `c < 2` some
instance has `‖P[A]‖ > c * max`. -/
def ConstantTwoSharp : Prop :=
  ∀ c : ℝ, c < 2 → ∃ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
    MaxValue (numRange A) (fun z => opn (polyAt B z)) M ∧ c * M < opn (polyOp A B)

/-- `W(A)` is compact, convex and contains the spectrum. -/
theorem reading_numRange_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numRange A) ∧ Convex ℝ (numRange A) ∧ spectrum ℂ A ⊆ numRange A := sorry

/-- The maximum over `W(A)` exists (nonempty compact set, continuous function). -/
theorem reading_matrix_max_exists {n m d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ∃ M, MaxValue (numRange A) (fun z => opn (polyAt B z)) M := sorry

/-- Direct paper, Theorem, inequality (eq:main). -/
theorem reading_direct_main (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℂ)
    (d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (numRange A) (fun z => opn (polyAt B z)) M) :
    opn (polyOp A B) ≤ 2 * M := sorry

/-- Direct paper, Theorem, second sentence: the constant two cannot be decreased uniformly. -/
theorem reading_direct_sharp : ConstantTwoSharp := sorry

/-- Direct paper, abstract, first sentence (the same inequality, all finite base and coefficient
dimensions). -/
theorem reading_direct_abstract_first : CompleteCrouzeixConjecture := sorry

/-- Direct paper, abstract, second sentence: the matrix conjecture holds, including matrices whose
numerical range is a point or a line segment. -/
theorem reading_direct_abstract_second :
    CompleteCrouzeixConjecture ∧
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      ((∃ z, numRange A = {z}) ∨ (∃ a b : ℂ, a ≠ b ∧ numRange A = segment ℝ a b)) →
      MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ 2 * M := sorry

/-- Complete paper, matrix Corollary, first sentence. -/
theorem reading_complete_matrix_cor_first (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (numRange A) (fun z => opn (polyAt B z)) M) :
    opn (polyOp A B) ≤ 2 * M := sorry

/-- Complete paper, matrix Corollary, "The constant is independent of both matrix sizes and the
degree": one real constant works for all sizes and degrees, and it is `2`. -/
theorem reading_complete_matrix_cor_independent :
    ∃ C : ℝ, C = 2 ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      MaxValue (numRange A) (fun z => opn (polyAt B z)) M → opn (polyOp A B) ≤ C * M := sorry

/-- Complete paper, matrix Corollary, "No smaller constant holds uniformly over these choices". -/
theorem reading_complete_matrix_cor_sharp : ConstantTwoSharp := sorry

end Mat

/-! ## Bounded operators on a complex Hilbert space -/

section Hil

/-- `W(A) = {⟨x, A x⟩ : ‖x‖ = 1}` (Mathlib's inner product is linear in the second slot). -/
def numRangeH {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

/-- `H ⊗ ℂ^m`, as `m` orthogonal copies of `H` (the Hilbert space direct sum, `ℓ²`-norm). -/
abbrev TensorC (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ) :=
  PiLp 2 (fun _ : Fin m => H)

/-- The operator `∑_{i,j} T_{ij} ⊗ E_{ij}` on `H ⊗ ℂ^m`, base first: `(x_j)_j ↦ (∑_j T_{ij} x_j)_i`. -/
noncomputable def blockOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (T : Fin m → Fin m → (H →L[ℂ] H)) (x : TensorC H m) : TensorC H m :=
  WithLp.toLp 2 (fun i => ∑ j, T i j (WithLp.ofLp x j))

/-- `P[A] = ∑_k A^k ⊗ B_k`; since `(A^k ⊗ B_k)(x ⊗ e_j) = ∑_i (B_k)_{ij} A^k x ⊗ e_i`, its
`(i,j)` block is `∑_k (B_k)_{ij} A^k`. -/
noncomputable def polyOpH {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m d : ℕ}
    (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (x : TensorC H m) : TensorC H m :=
  blockOp (fun i j => ∑ k : Fin (d + 1), B k i j • A ^ (k : ℕ)) x

/-- `‖f‖ ≤ c` as an operator-norm bound for a map `f` (it is linear and continuous in all uses). -/
def OpNormLE {E : Type*} [NormedAddCommGroup E] (f : E → E) (c : ℝ) : Prop :=
  ∀ x, ‖f x‖ ≤ c * ‖x‖

/-- The Hilbert-space complete Crouzeix statement, no separability: for every complex Hilbert
space, bounded `A`, `m`, `d`, `B`, and every nonnegative upper bound `c` of `‖P(z)‖` on `W(A)`,
`‖P[A]‖ ≤ 2c`.  For `W(A) ≠ ∅` this is `‖P[A]‖ ≤ 2 sup`; for `H = {0}` it is `0 ≤ 0`. -/
def HilbertCompleteCrouzeix : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (m d : ℕ) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (c : ℝ), 0 ≤ c →
    (∀ z ∈ numRangeH A, opn (polyAt B z) ≤ c) → OpNormLE (polyOpH A B) (2 * c)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complete paper, abstract, first sentence (and "No separability assumption is needed": `H` is
an arbitrary complex Hilbert space of any universe level `u`, any dimension). -/
theorem reading_complete_abstract_first : HilbertCompleteCrouzeix.{u} := sorry

/-- Corollary (Hilbert), `K` compact, convex, contains the spectrum, for `H ≠ {0}`. -/
theorem reading_hilbert_K [Nontrivial H] (A : H →L[ℂ] H) :
    IsCompact (closure (numRangeH A)) ∧ Convex ℝ (closure (numRangeH A)) ∧
    spectrum ℂ A ⊆ closure (numRangeH A) := sorry

/-- Corollary (Hilbert), eq:hilbert-polynomial, the supremum over `W(A)` written as a least upper
bound (`IsLUB`, no `sSup`), `H ≠ {0}`. -/
theorem reading_hilbert_polynomial_sup [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (s : ℝ)
    (hs : IsLUB ((fun z => opn (polyAt B z)) '' numRangeH A) s) :
    OpNormLE (polyOpH A B) (2 * s) := sorry

/-- Corollary (Hilbert), eq:hilbert-polynomial, the maximum over `K = closure W(A)`. -/
theorem reading_hilbert_polynomial_max [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) M) :
    OpNormLE (polyOpH A B) (2 * M) := sorry

/-- Corollary (Hilbert): `sup_{W(A)} = max_K` (the equality inside eq:hilbert-polynomial). -/
theorem reading_hilbert_sup_eq_max [Nontrivial H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (s : ℝ) :
    IsLUB ((fun z => opn (polyAt B z)) '' numRangeH A) s ↔
      MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) s := sorry

/-- Corollary (Hilbert), the degenerate case `H = {0}`: every evaluation is zero (`0 ≤ 0`). -/
theorem reading_hilbert_trivial_space [Subsingleton H] (A : H →L[ℂ] H) (m d : ℕ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    numRangeH A = ∅ ∧ ∀ x, polyOpH A B x = 0 := sorry

/-- Corollary (Hilbert): optimality of the constant two over all Hilbert spaces, `m`, `d`, `B`. -/
theorem reading_hilbert_sharp :
    ∀ c : ℝ, c < 2 → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (A : H →L[ℂ] H) (m d : ℕ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ),
      MaxValue (closure (numRangeH A)) (fun z => opn (polyAt B z)) M ∧
      ∃ x : TensorC H m, c * M * ‖x‖ < ‖polyOpH A B x‖ := sorry

/-! ### Rational extension -/

/-- Rational functional calculus: entries `p_{ij}(A) q_{ij}(A)⁻¹` (`Ring.inverse` is junk only for
non-units; units are guaranteed below when `q_{ij}` has no zero on `K`). -/
noncomputable def rationalOp {m : ℕ} (A : H →L[ℂ] H) (p q : Fin m → Fin m → Polynomial ℂ)
    (x : TensorC H m) : TensorC H m :=
  blockOp (fun i j => Polynomial.aeval A (p i j) * Ring.inverse (Polynomial.aeval A (q i j))) x

/-- The matrix value `F(z) = (p_{ij}(z) / q_{ij}(z))`. -/
noncomputable def ratAt {m : ℕ} (p q : Fin m → Fin m → Polynomial ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (p i j).eval z / (q i j).eval z

/-- The denominators are invertible operators when they have no zero on `K`. -/
theorem reading_rational_denominators_units [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (q : Fin m → Fin m → Polynomial ℂ)
    (hq : ∀ i j, ∀ z ∈ closure (numRangeH A), (q i j).eval z ≠ 0) :
    ∀ i j, IsUnit (Polynomial.aeval A (q i j)) := sorry

/-- Corollary (Hilbert): `K` is a complete 2-spectral set, rational form.  Every entry is `p/q`
with `q` zero-free on `K`; every rational function whose poles are outside `K` is of this form
(reduced fraction). -/
theorem reading_hilbert_rational [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (p q : Fin m → Fin m → Polynomial ℂ)
    (hq : ∀ i j, ∀ z ∈ closure (numRangeH A), (q i j).eval z ≠ 0) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (ratAt p q z)) M) :
    OpNormLE (rationalOp A p q) (2 * M) := sorry

/-! ### Holomorphic extension (partial) -/

/-- A cycle of finitely many weighted circles `(center, radius, integer weight)`; this is the only
kind of contour I could write down with Mathlib (circle integrals). -/
abbrev CircleCycle := List (ℂ × ℝ × ℤ)

/-- Winding number of the cycle about a point not on its circles. -/
noncomputable def windingSum (cyc : CircleCycle) (w : ℂ) : ℤ :=
  (cyc.map fun t => if dist w t.1 < t.2.1 then t.2.2 else 0).sum

/-- Dunford integral `f(A) = (1 / (2 π i)) ∑ n_t ∮_{C_t} f(z) (z - A)⁻¹ dz`. -/
noncomputable def dunford (cyc : CircleCycle) (f : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / (2 * Real.pi * Complex.I)) •
    (cyc.map fun t => (t.2.2 : ℂ) •
      circleIntegral (fun z => f z • Ring.inverse (z • (1 : H →L[ℂ] H) - A)) t.1 t.2.1).sum

/-- Corollary (Hilbert), eq:hilbert-holomorphic, in the part I can state: `U` open containing `K`,
`F` entrywise holomorphic on `U`, and `f_{ij}(A)` given by the Dunford integral over a cycle of
circles in `U` minus the spectrum, with winding number `1` on the spectrum and `0` outside `U`.
(General cycles, and the existence of such a circle cycle for every `U`, are not captured.) -/
theorem reading_hilbert_holomorphic [Nontrivial H] (A : H →L[ℂ] H) {m : ℕ}
    (U : Set ℂ) (hU : IsOpen U) (hKU : closure (numRangeH A) ⊆ U)
    (F : ℂ → Matrix (Fin m) (Fin m) ℂ) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U)
    (cyc : CircleCycle) (hpos : ∀ t ∈ cyc, 0 < t.2.1)
    (hcyc : ∀ t ∈ cyc, ∀ z, dist z t.1 = t.2.1 → z ∈ U ∧ z ∉ spectrum ℂ A)
    (hspec : ∀ w ∈ spectrum ℂ A, windingSum cyc w = 1)
    (hout : ∀ w, w ∉ U → windingSum cyc w = 0) (M : ℝ)
    (hM : MaxValue (closure (numRangeH A)) (fun z => opn (F z)) M) :
    OpNormLE (blockOp (fun i j => dunford cyc (fun z => F z i j) A)) (2 * M) := sorry

end Hil

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B, crouzeix)

Matrices: `Matrix (Fin n) (Fin n) ℂ`, positive sizes assumed as hypotheses `0 < n`, `0 < m`.
`W(A)` is `{star u ⬝ᵥ A *ᵥ u | star u ⬝ᵥ u = 1}` on `Fin n → ℂ`. The Kronecker product is
`Matrix.kroneckerMap`'s notation `⊗ₖ` with rows/columns indexed by `Fin n × Fin m`, base first
(`A ⊗ₖ B` has entry `(i,j),(i',j') = A i i' * B j j'`). Its operator norm `opn` is the norm of
`Matrix.toEuclideanCLM`, which is the l2 operator norm on `EuclideanSpace ℂ (Fin n × Fin m)`, and so
the Hilbert tensor product norm. Same `opn` is used for `P(z)` (indexed by `Fin m`).

Polynomials: coefficients `B : Fin (d+1) → M_m(ℂ)`, so degree at most `d` and no ℕ subtraction;
`z ^ (k : ℕ)` with `k : Fin (d+1)` cast.

Maximum over `W(A)`: `MaxValue S F M`: `M` is attained on `S` and bounds `F` on `S` (no `sSup`,
no `max`, no junk on empty sets). Existence is a separate theorem (`W(A)` nonempty compact for
`n > 0`). In the matrix theorems the hypothesis is `MaxValue ... M`, so the empty case (`n = 0`)
is vacuous and excluded by `0 < n` anyway.

"Cannot be decreased uniformly": for each `c < 2` there is an instance with `c * M < ‖P[A]‖`
(`M` the maximum). Instances with `M = 0` are allowed by the statement but they only help the
statement when `‖P[A]‖ > 0`, which for `c * 0 = 0` is the right reading of failure of `≤ c M`.

Hilbert space: `H : Type u` with `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`; no
separability, universe polymorphic. `W(A) = {inner x (A x) | ‖x‖ = 1}` (Mathlib's inner product is
conjugate-linear in the first slot, so `inner x (A x)` is the paper's `⟨x, Ax⟩` for either
convention up to the conjugation convention of the text, which does not change the set's
properties; the paper writes `⟨x,Ax⟩`, I use the same order). `K = closure W(A)`.

Tensor product `H ⊗ ℂ^m`: Mathlib has no Hilbert tensor product used here, so `H ⊗ ℂ^m` is
`PiLp 2 (Fin m → H)` (canonically isomorphic, base first), and `P[A]` is the operator whose `(i,j)`
block is `∑_k (B_k)_{ij} A^k`. This equals `∑ A^k ⊗ B_k`, but I did not prove that; it is
a modelling step. The operator norm `‖P[A]‖` is `OpNormLE (polyOpH A B) c`: `‖P[A] x‖ ≤ c * ‖x‖` for
all `x`. Since `P[A]` is linear and bounded, `‖P[A]‖ ≤ c` is equivalent, and the infimum is never
used.

Supremum over `W(A)`: statements use `IsLUB` (least upper bound of the image of a nonempty set) for
`H ≠ {0}`, avoiding `sSup`; `HilbertCompleteCrouzeix` instead uses all nonnegative upper bounds `c`,
which also covers `H = {0}` where `W = ∅` and every evaluation is zero ("supremum over the empty
set defined to be 0", giving `0 ≤ 0`). `reading_hilbert_sup_eq_max` says the least upper bound over
`W(A)` equals the maximum over `K`.

Optimality in the Hilbert case: for `c < 2` an instance on a (nontrivial) `Type` Hilbert space with
`c * M * ‖x‖ < ‖P[A] x‖` for some `x`, with `M` the maximum over `K`.

Holomorphic extension: Mathlib has no holomorphic functional calculus for non-normal operators.
I wrote the Dunford integral over finite weighted circle cycles (`circleIntegral`, resolvent via
`Ring.inverse`, whose junk value 0 on non-units never matters because the circles avoid the
spectrum by hypothesis). The hypotheses (cycle in `U \ spec A`, winding number 1 on the spectrum,
0 off `U`) are the usual Cauchy conditions. Not stated: arbitrary rectifiable cycles; that such a
circle cycle exists for every open `U ⊇ K` (it does not in general); independence of the cycle;
the full "holomorphic near `K`" statement. I also did not state the uniqueness or that the Dunford
integral agrees with the rational calculus.

Rational extension: entries `p_ij/q_ij` with `q_ij` zero-free on `K`, evaluation `p(A) * q(A)⁻¹`
with `Ring.inverse`; `IsUnit` is separately stated so the junk value is not used.
`ratAt` uses division with `/0 = 0` but only on `K`, where denominators are nonzero. The statement
"complete 2-spectral set" is the rational statement for every `m` (and polynomials as the special
case `q = 1`).

Abstract sentences of the complete paper beyond the first two (conformal map, condition number,
boundary density) are not stated.
-/

-- ===== reader C: runs/2026-12-02T1228Z/O/crouzeix/C/reading.lean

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
