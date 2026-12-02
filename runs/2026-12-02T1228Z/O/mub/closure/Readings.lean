import Mathlib

/-! Target O, run 2026-12-02T1228Z: readers A, B, C of mub, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1228Z/O/mub/A/reading.lean

/-!
# Blind reading A of O107: mutually unbiased bases in dimension six

Two papers: the Fourier paper (`fourier.tex`, the Fourier-vanishing theorem and the
exclusion of seven mutually unbiased bases) and the maximum paper (`maximum.tex`, the
maximum number of mutually unbiased bases in dimension six is three).
Vectors of `ℂ^d` are functions `Fin d → ℂ`, matrices are `Matrix (Fin 6) (Fin 6) ℂ`,
indices run over `Fin 6 = {0, …, 5}` as in the text.
-/

open Complex

namespace ReaderA

/-! ## Complex Hadamard matrices of order six -/

/-- A complex Hadamard matrix of order six: every entry lies on the unit circle and
`H^* H = 6 I`. -/
def IsComplexHadamard6 (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j, ‖H i j‖ = 1) ∧ H.conjTranspose * H = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)

/-- Balanced integer vectors: `a ∈ ℤ⁶` with `∑ a_i = 0`. -/
def Balanced : Type := {a : Fin 6 → ℤ // ∑ i, a i = 0}

/-- `g_H(a) = (1/6) ∑_k ∏_i H(i,k)^{a_i}` for balanced `a`; negative exponents use the
integer power `zpow` (the entries are nonzero for a Hadamard matrix). -/
noncomputable def g (H : Matrix (Fin 6) (Fin 6) ℂ) (a : Balanced) : ℂ :=
  (1 / 6 : ℂ) * ∑ k : Fin 6, ∏ i : Fin 6, H i k ^ a.1 i

/-- The charge `α = (1,1,1,-1,-1,-1)`. -/
def alpha : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

lemma alpha_sum : ∑ i, alpha i = 0 := by decide

/-- The coordinate permutation `πα`, with `(πα)_i = α_{π(i)}`; it is again balanced. -/
def permAlpha (π : Equiv.Perm (Fin 6)) : Balanced :=
  ⟨alpha ∘ π, by rw [← alpha_sum]; exact Equiv.sum_comp π alpha⟩

/-- Hadamard equivalence: `H'` arises from `H` by row and column permutations and by
multiplying individual rows and columns by elements of the unit circle:
`H'(i,j) = u_i H(σ i, τ j) v_j` with `|u_i| = |v_j| = 1`. -/
def HadamardEquiv (H H' : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ), (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
    ∀ i j, H' i j = u i * H (σ i) (τ j) * v j

/-- `ω = exp(2π i / 3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

open Classical in
/-- The exponents `t_{ij}` of eq:cubic-matrix. -/
noncomputable def tExp (i j : Fin 6) : ℤ :=
  if i = 0 ∨ j = 0 ∨ i = j then 0
  else if ((i : ℤ) - j ≡ 1 [ZMOD 5]) ∨ ((i : ℤ) - j ≡ -1 [ZMOD 5]) then 1
  else -1

/-- Tao's cubic matrix `T = (ω^{t_{ij}})`. -/
noncomputable def T : Matrix (Fin 6) (Fin 6) ℂ := fun i j => ω ^ tExp i j

/-- Fourier paper, Theorem (Fourier vanishing). -/
theorem readingMUB_fourier_vanishing (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hH : IsComplexHadamard6 H) (hT : ¬ HadamardEquiv T H) :
    ∀ π : Equiv.Perm (Fin 6), g H (permAlpha π) = 0 := sorry

/-! ## Mutually unbiased bases -/

/-- `⟨u, v⟩ = ∑_j conj(u_j) v_j`. -/
noncomputable def ip {d : ℕ} (u v : Fin d → ℂ) : ℂ := ∑ j, star (u j) * v j

/-- An orthonormal basis of `ℂ^d`, as a family `b_0, …, b_{d-1}` with
`⟨b_i, b_j⟩ = δ_{ij}` (`d` orthonormal vectors in `ℂ^d` form a basis). -/
def IsOrthonormalBasis {d : ℕ} (b : Fin d → Fin d → ℂ) : Prop :=
  ∀ i j, ip (b i) (b j) = if i = j then 1 else 0

/-- Two orthonormal bases are mutually unbiased if `|⟨b, c⟩|^2 = 1/d` for all `b ∈ B`,
`c ∈ C`. -/
def MutuallyUnbiased {d : ℕ} (b c : Fin d → Fin d → ℂ) : Prop :=
  ∀ i j, ‖ip (b i) (c j)‖ ^ 2 = 1 / (d : ℝ)

/-- There are `m` pairwise mutually unbiased orthonormal bases of `ℂ^d`. -/
def HasMUBFamily (d m : ℕ) : Prop :=
  ∃ B : Fin m → Fin d → Fin d → ℂ, (∀ r, IsOrthonormalBasis (B r)) ∧
    ∀ r s, r ≠ s → MutuallyUnbiased (B r) (B s)

/-- `N(d) = n`: `n` is the largest number of pairwise mutually unbiased orthonormal bases
of `ℂ^d` (the maximum exists and equals `n`). -/
def NEq (d n : ℕ) : Prop := IsGreatest {m | HasMUBFamily d m} n

/-- `N(d) ≤ n`: no family of more than `n` pairwise mutually unbiased orthonormal bases. -/
def NLe (d n : ℕ) : Prop := ∀ m, HasMUBFamily d m → m ≤ n

/-- Fourier paper, Theorem (No complete family): there are no seven orthonormal bases
`B_1, …, B_7` of `ℂ⁶` with `|⟨b_{r,i}, b_{s,j}⟩|^2 = 1/6` for `r ≠ s`. -/
theorem readingMUB_no_complete_family :
    ¬ ∃ b : Fin 7 → Fin 6 → Fin 6 → ℂ, (∀ r, IsOrthonormalBasis (b r)) ∧
      ∀ r s, r ≠ s → ∀ i j, ‖ip (b r i) (b s j)‖ ^ 2 = 1 / (6 : ℝ) := sorry

/-- Fourier paper: "Theorem therefore gives `N(6) ≤ 5`". -/
theorem readingMUB_N6_le_five : NLe 6 5 := sorry

/-- Maximum paper, Theorem (mathematical content): there are no four pairwise mutually
unbiased orthonormal bases in `ℂ⁶`. -/
theorem readingMUB_no_four : ¬ HasMUBFamily 6 4 := sorry

/-- Maximum paper, Theorem: "Consequently, `N(6) = 3`". -/
theorem readingMUB_N6_eq_three : NEq 6 3 := sorry

/-- Maximum paper, Theorem (both sentences together). -/
theorem readingMUB_maximum_thm : ¬ HasMUBFamily 6 4 ∧ NEq 6 3 := sorry

/-- Maximum paper, abstract's first sentence: the maximum number of mutually unbiased
orthonormal bases in `ℂ⁶` is three. -/
theorem readingMUB_abstract : IsGreatest {m | HasMUBFamily 6 m} 3 := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Complex Hadamard matrix of order six: `H ∈ T^{6×6}` is `‖H i j‖ = 1` for all entries,
  and `H^* H = 6 I` is `H.conjTranspose * H = 6 • 1`.
* `g_H(a)`: defined only on the subtype `Balanced` of `a : Fin 6 → ℤ` with `∑ a_i = 0`
  (the balancing condition is part of the domain, as in eq:g-definition). Negative exponents
  are integer powers (`zpow`) in `ℂ`; for a Hadamard matrix all entries have modulus one, so
  no `0⁻¹` junk occurs. The factor `1/6` is a nonzero constant (no division by zero).
* `α = (1,1,1,-1,-1,-1)` indexed by `Fin 6`.
* Coordinate permutations: `(πα)_i = α_{π(i)}` (`alpha ∘ π`). Since the theorem quantifies
  over every permutation `π`, the choice between `α ∘ π` and `α ∘ π⁻¹` is immaterial.
* Hadamard equivalence: `H' i j = u_i * H (σ i) (τ j) * v_j` with `σ, τ` permutations and
  `u, v` unimodular (row/column permutations and multiplication of rows and columns by
  elements of `T`). This relation is symmetric; the theorem uses "`H` is not equivalent to
  `T`" as `¬ HadamardEquiv T H`.
* `ω = exp(2π i / 3)` via `Complex.exp`. The exponents `t_{ij}` are integers; `T i j` is
  `ω ^ t_{ij}` (`zpow`, `ω ≠ 0`). "`i - j ≡ ±1 (mod 5)`" is read for `i, j ∈ {1, …, 5}` as
  `Int.ModEq 5 (i - j) 1 ∨ Int.ModEq 5 (i - j) (-1)` on the integer values of the indices;
  the first case (`i = 0` or `j = 0` or `i = j`) takes precedence, as in the display.
* Inner product: `⟨u, v⟩ = ∑_j conj(u_j) v_j` written directly (`ip`).
* Orthonormal basis of `ℂ^d`: an indexed family of `d` vectors with `⟨b_i, b_j⟩ = δ_{ij}`;
  such a family is automatically a basis. Mutually unbiased: `|⟨b_i, c_j⟩|^2 = 1/d` for all
  `i, j` (real division by `d`; only `d = 6` is used, so no division by zero).
* Families: indexed by `Fin m`, pairwise mutually unbiased for distinct indices. Equal bases
  can never be mutually unbiased when `d ≥ 2` (the self inner product has modulus one), so
  indexed families are automatically families of distinct bases.
* `N(d)` as "the largest number": never defined as a number via `sSup`/`Nat.find`. Instead
  `N(d) = n` is `IsGreatest {m | HasMUBFamily d m} n` (the maximum exists and equals `n`)
  and `N(d) ≤ n` is the upper-bound statement `∀ m, HasMUBFamily d m → m ≤ n`. For `d = 6`
  the set is nonempty (it contains `0`), so this upper-bound reading of `N(6) ≤ 5` is the
  intended one, and no junk value can make it true vacuously.
* The No-complete-family Theorem is stated verbatim with seven bases indexed by `Fin 7`
  (the text's `1 ≤ r ≤ 7`) and the condition `|⟨b_{r,i}, b_{s,j}⟩|^2 = 1/6` for `r ≠ s`.
* `N(6) ≤ 5` is stated as its own theorem; the text derives it from the No-complete-family
  Theorem and Weiner's completion theorem, which is not formalized here.
* Maximum paper: the computer-assisted qualification ("under the arithmetic and compiler
  conditions ... certifies") is dropped; only the mathematical content is stated: no four
  pairwise mutually unbiased orthonormal bases in `ℂ⁶`, and `N(6) = 3`, separately and
  together. The abstract's first sentence ("the maximum number ... is three") is the same
  `IsGreatest` statement written out.
-/

-- ===== reader B: runs/2026-12-02T1228Z/O/mub/B/reading.lean

open scoped BigOperators ComplexConjugate

namespace ReaderB

/-! ## Complex Hadamard matrices of order six and the character sums g_H -/

/-- A complex Hadamard matrix of order six: unimodular entries and `H* H = 6 I`. -/
def IsComplexHadamard (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j, ‖H i j‖ = 1) ∧ H.conjTranspose * H = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)

/-- The balancing condition on an exponent vector `a ∈ ℤ⁶`: `∑ aᵢ = 0`. -/
def IsBalanced (a : Fin 6 → ℤ) : Prop := ∑ i, a i = 0

/-- `g_H(a) = (1/6) ∑ₖ ∏ᵢ H(i,k)^{aᵢ}` with integer (`zpow`) exponents.  Total: for a Hadamard
matrix all entries are nonzero, so negative exponents are honest inverses.  The balancing
condition is a hypothesis in the theorems, not built into the definition. -/
noncomputable def g (H : Matrix (Fin 6) (Fin 6) ℂ) (a : Fin 6 → ℤ) : ℂ :=
  (1 / 6 : ℂ) * ∑ k : Fin 6, ∏ i : Fin 6, H i k ^ a i

/-- The charge `α = (1,1,1,-1,-1,-1)`. -/
def α : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

/-- The coordinate permutation `π α`, `(π a)(π i) = a i`, i.e. `π a = a ∘ π⁻¹`. -/
def permCoord (π : Equiv.Perm (Fin 6)) (a : Fin 6 → ℤ) : Fin 6 → ℤ := a ∘ π.symm

/-- Hadamard equivalence: row and column permutations and multiplication of individual rows and
columns by unit-modulus complex numbers. -/
def HadamardEquiv (H H' : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ℂ),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ ∀ i j, H' i j = u i * v j * H (σ i) (τ j)

/-- `ω = exp(2πi/3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

open Classical in
/-- The exponent matrix `t_{ij}` of the cubic matrix: `0` if `i = 0`, `j = 0` or `i = j`; `1` if
`i, j ∈ {1..5}` and `i - j ≡ ±1 (mod 5)`; `-1` otherwise. -/
noncomputable def cubicExp (i j : Fin 6) : ℤ :=
  if i = 0 ∨ j = 0 ∨ i = j then 0
  else if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≡ 1 [ZMOD 5] ∨ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≡ -1 [ZMOD 5]
    then 1 else -1

/-- The cubic matrix `T = (ω^{t_ij})`. -/
noncomputable def cubicT : Matrix (Fin 6) (Fin 6) ℂ := fun i j => ω ^ cubicExp i j

/-- The Fourier vanishing theorem: a complex Hadamard matrix of order six not equivalent to `T`
has `g_H(π α) = 0` for every coordinate permutation `π` (`π α` is balanced). -/
theorem readingFourier_vanishing (H : Matrix (Fin 6) (Fin 6) ℂ) (hH : IsComplexHadamard H)
    (hT : ¬ HadamardEquiv H cubicT) :
    ∀ π : Equiv.Perm (Fin 6), g H (permCoord π α) = 0 := sorry

/-! ## Mutually unbiased bases -/

/-- `⟨u, v⟩ = ∑ⱼ conj(uⱼ) vⱼ`. -/
def ip {d : ℕ} (u v : Fin d → ℂ) : ℂ := ∑ j, conj (u j) * v j

/-- `B` is an orthonormal basis of `ℂ^d` (`d` orthonormal vectors in `d` dimensions). -/
def IsONB {d : ℕ} (B : Fin d → Fin d → ℂ) : Prop :=
  ∀ i j, ip (B i) (B j) = if i = j then 1 else 0

/-- `B : Fin r → ONB` is a family of `r` pairwise mutually unbiased orthonormal bases of `ℂ^d`:
`|⟨b_{s,i}, b_{t,j}⟩|² = 1/d` for `s ≠ t`.  (`1/d` is not a junk value for `d ≥ 1`; for `d = 0`
the conditions are vacuous.)  A family indexed by `Fin r` lists `r` distinct bases, since two
equal bases would have an inner product of modulus one. -/
def IsMUBFamily (d r : ℕ) (B : Fin r → Fin d → Fin d → ℂ) : Prop :=
  (∀ s, IsONB (B s)) ∧
    ∀ s t, s ≠ t → ∀ i j, Complex.normSq (ip (B s i) (B t j)) = 1 / (d : ℝ)

/-- There exist `m` pairwise mutually unbiased orthonormal bases of `ℂ^d`. -/
def HasMUB (d m : ℕ) : Prop := ∃ B : Fin m → Fin d → Fin d → ℂ, IsMUBFamily d m B

/-- `N(d) = n`: `n` is the largest number of pairwise mutually unbiased orthonormal bases of
`ℂ^d` (some family of size `n` exists and none of any larger size).  Stating the value as a
predicate avoids `sSup`/`sInf` of possibly empty or unbounded sets. -/
def IsNumberMUB (d n : ℕ) : Prop := HasMUB d n ∧ ∀ m, HasMUB d m → m ≤ n

/-- Fourier paper, "No complete family": there do not exist seven pairwise mutually unbiased
orthonormal bases of `ℂ⁶`. -/
theorem readingFourier_noCompleteFamily : ¬ ∃ B : Fin 7 → Fin 6 → Fin 6 → ℂ, IsMUBFamily 6 7 B :=
  sorry

/-- Fourier paper: `N(6) ≤ 5`: no `m` pairwise mutually unbiased bases for `m ≥ 6`, equivalently
every family has at most five members (using Weiner's completion theorem in the source). -/
theorem readingFourier_N6_le_five : ∀ m, HasMUB 6 m → m ≤ 5 := sorry

/-- Maximum paper, main theorem (mathematical content), first part: no four pairwise mutually
unbiased orthonormal bases of `ℂ⁶`. -/
theorem readingMax_noFour : ¬ HasMUB 6 4 := sorry

/-- Maximum paper, main theorem: `N(6) = 3`. -/
theorem readingMax_N6_eq_three : IsNumberMUB 6 3 := sorry

/-- Maximum paper, theorem as stated, both sentences together. -/
theorem readingMax_theorem : ¬ HasMUB 6 4 ∧ IsNumberMUB 6 3 := sorry

/-- Maximum paper, abstract's first sentence: the maximum number of mutually unbiased
orthonormal bases in `ℂ⁶` is three. -/
theorem readingMax_abstract : IsNumberMUB 6 3 := sorry

/-
Ambiguities and choices.

* Hadamard: `H : Matrix (Fin 6) (Fin 6) ℂ`, indices `0..5` as `Fin 6`; `‖H i j‖ = 1` and
  `Hᴴ * H = 6 • 1`.
* `g_H`: defined for every `a : Fin 6 → ℤ` with `zpow`; for unimodular entries `zpow` of a nonzero
  number is the genuine power, so negative exponents are no junk.  Balancing is `IsBalanced`; the
  Fourier theorem only uses `π α`, which is balanced (sum zero), so the hypothesis is not needed.
  The division by `6` is in `ℂ` by the literal `1/6`.
* Coordinate permutation: `π a = a ∘ π⁻¹`.  The set of `π α` is the same for the other choice.
* Hadamard equivalence: exactly row/column permutations and unimodular row/column multipliers:
  `H' i j = u i * v j * H (σ i) (τ j)`; no transposition or conjugation allowed (the text does not
  list them).
* `ω = exp(2πi/3)`; `T = (ω^{t_ij})` with `zpow` (exponent `-1` is an honest inverse, `ω ≠ 0`).
  The residue conditions are `Int.ModEq` mod `5` on the representatives `0..5`.  Entries of
  `i = 0`, `j = 0` or `i = j` get exponent `0`.
* Mutually unbiased: orthonormal bases are `d`-tuples of vectors with orthonormal Gram matrix (so
  bases); a family is an indexed tuple; unbiasedness is `normSq ⟨b, c⟩ = 1/d` for bases with
  different indices.
* `N(d)`: a predicate `IsNumberMUB d n` ("`n` is the largest size of a family") rather than a
  `sSup`/`Finset.max`; no value is computed from an empty or unbounded set.  `N(6) ≤ 5`
  is stated as "no family has more than five members".
* The Maximum paper's main theorem is computer-assisted under binary64 arithmetic and compiler
  conditions; the stated conditions are not formalised.  Only the mathematical content is stated:
  no four bases and `N(6) = 3`.  The lower bound `N(6) ≥ 3` (existence of three) is part of
  `IsNumberMUB 6 3`.
* The Fourier paper's claim of an exact certificate and the completion theorem of Weiner are not
  stated as theorems; `N(6) ≤ 5` is the paper's consequence.
* No `sSup`, `limUnder`, `Real.log` or `rpow`; no natural-number subtraction.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T1228Z/O/mub/C/reading.lean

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
