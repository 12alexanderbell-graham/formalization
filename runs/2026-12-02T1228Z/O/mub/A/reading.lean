import Mathlib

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
