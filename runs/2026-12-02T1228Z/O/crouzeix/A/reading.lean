import Mathlib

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
