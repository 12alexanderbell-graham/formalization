import Mathlib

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
