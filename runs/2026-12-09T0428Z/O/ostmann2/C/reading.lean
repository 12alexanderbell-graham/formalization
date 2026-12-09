import Mathlib

namespace ReaderC2

/-- The positive primes 𝒫, read as the primes in ℕ (ℕ₀ is modelled by ℕ). -/
def posPrimes : Set ℕ := {p : ℕ | p.Prime}

/-- A + B = {a + b : a ∈ A, b ∈ B}, written out directly (not pointwise `Set` addition). -/
def sumSet (A B : Set ℕ) : Set ℕ := {n : ℕ | ∃ a ∈ A, ∃ b ∈ B, n = a + b}

/-- Symmetric difference X △ Y, written out directly. -/
def symDiff' (X Y : Set ℕ) : Set ℕ := {n : ℕ | (n ∈ X ∧ n ∉ Y) ∨ (n ∈ Y ∧ n ∉ X)}

/-- "has at least two elements": there are two distinct members. -/
def AtLeastTwo (X : Set ℕ) : Prop := ∃ x ∈ X, ∃ y ∈ X, x ≠ y

/-- "composite": at least 2 and not prime (so 0 and 1 are not composite). -/
def Composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- Theorem "Two infinite summands" (label `thm:main`, 02-preliminaries.tex). -/
theorem reading_main :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (symDiff' (sumSet A B) posPrimes).Finite := sorry

/-- Lemma "Finite summands" (label `lem:finite-factor`), statement only.
"A + B agrees with 𝒫 outside a finite set" is rendered literally as an existential over a
finite exceptional set `F`. -/
theorem reading_finite_factor (A B : Set ℕ) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (h : ∃ F : Set ℕ, F.Finite ∧ ∀ n : ℕ, n ∉ F → (n ∈ sumSet A B ↔ n ∈ posPrimes)) :
    A.Infinite ∧ B.Infinite := sorry

/-- Introduction sentence: if |A|, |B| ≥ 2 and A + B contains every sufficiently large prime,
then A + B contains infinitely many composite numbers. -/
theorem reading_intro_composite (A B : Set ℕ) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (h : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → p ∈ sumSet A B) :
    {n : ℕ | n ∈ sumSet A B ∧ Composite n}.Infinite := sorry

end ReaderC2

/-!
## Ambiguities and choices (Reader C)

* ℕ₀ is modelled by `ℕ`. Subsets of ℕ₀ are `Set ℕ`, so "A, B ⊆ ℕ₀" needs no extra hypothesis.
* "Positive primes" 𝒫: taken as `{p | p.Prime}`. Mathlib's `Nat.Prime` already requires p ≥ 2,
  so 0 and 1 are excluded. I read "positive" as the usual meaning of prime (no sign issue in ℕ).
* A + B: written out as `{n | ∃ a ∈ A, ∃ b ∈ B, n = a + b}`. I did not use Mathlib's pointwise
  `Set` addition, to avoid depending on an instance I have not checked.
* Symmetric difference: written out as `{n | (n ∈ X ∧ n ∉ Y) ∨ (n ∈ Y ∧ n ∉ X)}`. Mathlib's `∆`
  on sets was not used, for the same reason.
* "Infinite": `Set.Infinite` (i.e. `¬ Set.Finite`). "Finite" is `Set.Finite`. Both are
  total predicates, so no `ncard`/`Nat.card` (which give 0 on infinite sets) and no `sSup`/`sInf`
  appear anywhere.
* "Asymptotically equal" (symmetric difference finite) is used literally inside
  `reading_main`, as `(symDiff' … ).Finite`.
* "At least two elements" (|A| ≥ 2): rendered as `∃ x ∈ X, ∃ y ∈ X, x ≠ y`. This avoids
  `encard`/`ncard` entirely, and it is equivalent to `2 ≤ X.encard`.
* "A + B agrees with 𝒫 outside a finite set" (Lemma `lem:finite-factor`): rendered as
  `∃ F finite, ∀ n ∉ F, (n ∈ A+B ↔ n ∈ 𝒫)`. This is the literal wording. It is equivalent to
  "symmetric difference finite", which is the definition of "asymptotically equal" in the
  introduction.
* "A, B ⊂ ℕ₀" in the lemma: the `⊂` symbol is read as ordinary inclusion (⊆), not proper
  inclusion. The conclusion "both infinite" makes proper inclusion unnecessary, and the
  introduction and Theorem `thm:main` use ⊆ for the same kind of object.
* "Sufficiently large prime": rendered as `∃ N, ∀ p, p.Prime → N ≤ p → p ∈ A + B`. The
  threshold N is existentially quantified in ℕ, so it always exists when the bound is meant.
* "Composite": `1 < n ∧ ¬ n.Prime`. This is the standard meaning: at least 2 and not prime.
  0 and 1 are not composite. The source does not define the term, so I chose this.
* "Contains infinitely many composite numbers": `{n | n ∈ A + B ∧ Composite n}.Infinite`.
* Lemma hypotheses use `A.Infinite`/`B.Infinite` in the conclusion, not `ncard` or `encard`
  comparisons, so the claims never rely on `ncard` of an infinite set.
* Mathlib names used: `Nat.Prime`, `Set.Infinite`, `Set.Finite`. Their arity and meaning were
  not checked in Mathlib's source by me, beyond the standard usage. The file compiles with
  `sorry` only in the three claim theorems.
-/
