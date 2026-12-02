import Mathlib

/-!
Blind reading C of target O, family `mub`: O107, the Fourier vanishing theorem for complex
Hadamard matrices of order six (paper `fourier.tex`) and the maximum number of mutually
unbiased bases in dimension six (paper `maximum.tex`).

Representation choices are listed in the comment block at the end of this file.
-/

namespace ReaderC

open Complex

/-! ### Complex Hadamard matrices of order six -/

/-- A complex Hadamard matrix of order six: `|H_ij| = 1` and `H* H = 6 I`. -/
def IsComplexHadamard6 (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j, ‖H i j‖ = 1) ∧ Matrix.conjTranspose H * H = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)

/-- Balancing condition for exponent vectors `a ∈ ℤ^6`: the entries sum to zero. -/
def IsBalanced (a : Fin 6 → ℤ) : Prop :=
  ∑ i, a i = 0

/-- The normalized character sum
`g_H(a) = (1/6) ∑_k ∏_i H(i, k)^{a_i}`. The exponents are integers, so `zpow` is used;
the entries of a complex Hadamard matrix are nonzero, so no junk value `0^{-1}` arises.
The balancing condition is not built into the definition: it is a hypothesis wherever
`g_H` is used in a theorem. -/
noncomputable def gH (H : Matrix (Fin 6) (Fin 6) ℂ) (a : Fin 6 → ℤ) : ℂ :=
  (1 / 6 : ℂ) * ∑ k : Fin 6, ∏ i : Fin 6, (H i k) ^ (a i)

/-- The charge `α = (1, 1, 1, -1, -1, -1)`. -/
def alpha : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

/-- Coordinate permutation action `(π α)_i = α_{π⁻¹(i)}`. -/
def permAction (π : Equiv.Perm (Fin 6)) (a : Fin 6 → ℤ) : Fin 6 → ℤ :=
  fun i => a (π.symm i)

/-- Hadamard equivalence: `K` is obtained from `H` by row and column permutations and by
multiplying individual rows and columns by unimodular scalars (elements of the unit circle). -/
def HadamardEquiv (H K : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
    ∀ i j, K i j = u i * v j * H (σ i) (τ j)

/-- `ω = exp(2 π i / 3)`. -/
noncomputable def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-- The exponent matrix `t_ij` of eq:cubic-matrix. Index `0` is the initial index; the other
five indices carry the cycle structure. The case "i-j ≡ ±1 (mod 5)" is written with the
nonnegative remainder `Int.emod`. -/
def cubicExponent (i j : Fin 6) : ℤ :=
  if i = 0 ∨ j = 0 ∨ i = j then 0
  else if ((i.val : ℤ) - j.val) % 5 = 1 ∨ ((i.val : ℤ) - j.val) % 5 = 4 then 1
  else -1

/-- The cubic matrix `T = (ω^{t_ij})`. -/
noncomputable def cubicMatrix : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => omega ^ (cubicExponent i j)

/-! ### Fourier vanishing (paper `fourier.tex`) -/

/-- The Fourier vanishing theorem: every complex Hadamard matrix of order six not equivalent
to the cubic matrix has `g_H(π α) = 0` for every coordinate permutation `π`. -/
theorem reading_mub_fourier_vanishing :
    ∀ H : Matrix (Fin 6) (Fin 6) ℂ, IsComplexHadamard6 H → ¬ HadamardEquiv H cubicMatrix →
      ∀ π : Equiv.Perm (Fin 6), gH H (permAction π alpha) = 0 := sorry

/-- The cubic matrix is a complex Hadamard matrix (the text states that it and its
entrywise square are Hadamard). -/
theorem reading_mub_cubic_is_hadamard : IsComplexHadamard6 cubicMatrix := sorry

/-- The charge `α` is balanced, so `g_H(π α)` is in the scope of the balanced-exponent
definition. -/
theorem reading_mub_alpha_balanced : IsBalanced alpha := sorry

/-! ### Mutually unbiased bases in dimension `d` -/

/-- The inner product `⟨u, v⟩ = ∑_j conj(u_j) v_j` on `ℂ^d`. -/
def ipC {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ j, (starRingEnd ℂ) (u j) * v j

/-- An orthonormal basis of `ℂ^d`: `d` vectors with `⟨b_i, b_j⟩ = δ_ij`. An orthonormal
family of `d` vectors in `ℂ^d` is automatically a basis. -/
def IsOrthonormalBasis {d : ℕ} (b : Fin d → (Fin d → ℂ)) : Prop :=
  ∀ i j, ipC (b i) (b j) = if i = j then 1 else 0

/-- Two orthonormal bases are mutually unbiased: `|⟨b, c⟩|^2 = 1/d` for all vectors. -/
def AreMUB {d : ℕ} (b c : Fin d → (Fin d → ℂ)) : Prop :=
  ∀ i j, ‖ipC (b i) (c j)‖ ^ 2 = 1 / (d : ℝ)

/-- A family of `m` pairwise mutually unbiased orthonormal bases in `ℂ^d`. -/
def MUBFamilyOfSize (d m : ℕ) : Prop :=
  ∃ B : Fin m → (Fin d → (Fin d → ℂ)),
    (∀ r, IsOrthonormalBasis (B r)) ∧
    ∀ r s, r ≠ s → AreMUB (B r) (B s)

/-- `N(d) = n`, read as "`n` is the largest number of pairwise mutually unbiased orthonormal
bases in `ℂ^d`": some family of `n` bases exists, and every family has at most `n` bases.
This avoids any junk value of a maximum or supremum: the statement says the maximum exists
and equals `n`. -/
def IsMaxMUBCount (d n : ℕ) : Prop :=
  MUBFamilyOfSize d n ∧ ∀ m : ℕ, MUBFamilyOfSize d m → m ≤ n

/-- The No-complete-family theorem: there are no seven pairwise mutually unbiased orthonormal
bases of `ℂ^6`. -/
theorem reading_mub_no_complete_family : ¬ MUBFamilyOfSize 6 7 := sorry

/-- `N(6) ≤ 5`, stated as: every MUB family in `ℂ^6` has at most five bases. The text
derives it from the No-complete-family theorem with Weiner's completion theorem. -/
theorem reading_mub_N6_le_5 : ∀ m : ℕ, MUBFamilyOfSize 6 m → m ≤ 5 := sorry

/-- The maximum paper's main content: there are no four pairwise mutually unbiased orthonormal
bases in `ℂ^6` (computer-assisted in the text). -/
theorem reading_mub_maximum_no_four : ¬ MUBFamilyOfSize 6 4 := sorry

/-- The maximum paper's main content: `N(6) = 3`. -/
theorem reading_mub_maximum_N6_eq_3 : IsMaxMUBCount 6 3 := sorry

/-- The first sentence of the maximum paper's abstract: the maximum number of mutually
unbiased orthonormal bases in `ℂ^6` is three. -/
theorem reading_mub_maximum_abstract_sentence : IsMaxMUBCount 6 3 := sorry

/- Comment block: ambiguities and choices

* Complex Hadamard matrix: `H : Matrix (Fin 6) (Fin 6) ℂ` with `‖H i j‖ = 1` and
  `Matrix.conjTranspose H * H = 6 • 1`. The text writes `H* H = 6I`, with `H*` the conjugate
  transpose, which is what `conjTranspose` gives.
* The torus `T` of the text is the unit circle `{z : ‖z‖ = 1}`, written as `‖·‖ = 1`
  throughout.
* `g_H(a)`: the sum is `(1/6) ∑_k ∏_i H(i,k)^{a_i}` over `ℂ` with `zpow`. The exponents are
  in `ℤ`. Negative exponents are unambiguous because the entries of `H` are unimodular, hence
  nonzero. The balancing condition `∑ a_i = 0` is not part of the definition of `gH`; each
  theorem that uses `gH` on a specific vector is stated for the vector `permAction π alpha`,
  which is balanced because `alpha` is. The balancing condition is stated separately
  (`reading_mub_alpha_balanced`).
* Charge `α = (1,1,1,-1,-1,-1)`: `alpha`, with entries indexed by `Fin 6`.
* Coordinate permutation action: `(π α)_i = α_{π⁻¹(i)}` (`permAction`). The other convention
  `α_{π(i)}` gives the same set of vectors as `π` ranges over all permutations, so the
  quantifier "for every coordinate permutation" is unaffected.
* Hadamard equivalence: `HadamardEquiv H K` means `K i j = u i * v j * H (σ i) (τ j)` for
  row and column permutations `σ, τ` and unimodular scalars `u, v`. The text's "multiplication
  of individual rows and columns by elements of the unit circle" is this unimodular scaling.
* `ω = exp(2 π i / 3)`, and the cubic matrix `T` of eq:cubic-matrix: exponents `t_ij` as
  defined by cases. The condition "i - j ≡ ±1 (mod 5)" is written as the nonnegative
  remainder of `i - j` modulo five being `1` or `4`, with `Int.emod`. The "otherwise"
  branch gives `-1`. Indices are read as the natural numbers `0..5` of `Fin 6`.
* Orthonormal basis of `ℂ^d` with `⟨u, v⟩ = ∑_j conj(u_j) v_j` (`ipC`, using
  `starRingEnd ℂ`). The text writes `⟨u, v⟩ = ∑ conj(u_j) v_j`. An orthonormal basis is a
  family of `d` vectors with `⟨b_i, b_j⟩ = δ_ij`; a `d`-element orthonormal family in `ℂ^d` is
  a basis, so no separate spanning condition is needed.
* Mutually unbiased: `|⟨b, c⟩|^2 = 1/d` for all `b ∈ B`, `c ∈ C` (`AreMUB`).
* `N(d)`: written as `IsMaxMUBCount d n`. The brief asks to avoid junk values of a maximum or
  a supremum. This predicate states that a family of size `n` exists and that no family is
  larger, so the maximum exists and equals `n`. `N(d) = n` and `IsMaxMUBCount d n` are read
  as the same statement.
* No-complete-family: `MUBFamilyOfSize 6 7` is the statement "there are no seven pairwise
  mutually unbiased orthonormal bases of ℂ^6", as the text states it (the seven bases are
  indexed by `Fin 7`, i.e. `1 ≤ r ≤ 7`).
* "N(6) ≤ 5" is `∀ m, MUBFamilyOfSize 6 m → m ≤ 5`, which is the content of the text's
  inference from the No-complete-family theorem and the completion theorem. The completion
  theorem itself is not formalized here. This is a direct reading of "N(6) ≤ 5", not of
  the implication from Weiner's theorem.
* Maximum paper: "no four pairwise mutually unbiased orthonormal bases in `ℂ^6`" is
  `¬ MUBFamilyOfSize 6 4`. "N(6) = 3" is `IsMaxMUBCount 6 3`. The abstract's first sentence
  ("the maximum number of mutually unbiased orthonormal bases in `ℂ^6` is three") is
  `IsMaxMUBCount 6 3` again, since that is its mathematical content.
* The Fourier paper's sentence "Orthogonality gives `g_H(e_i - e_j) = 0`" is not a separate
  theorem; the brief asks for the Fourier vanishing theorem only.
* Missing from the excerpts: the body of the Fourier paper beyond the stated theorems, and
  the paper's appendices. Only the theorems and abstract lines that the excerpts give are read.
-/

end ReaderC
