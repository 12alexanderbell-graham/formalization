import Mathlib
/-! Readings of run 2026-12-09T0428Z (O5, second challenge), concatenated verbatim from A/, B/, C/reading.lean (import lines dropped). -/

/-!
Blind reading A of "The additive indecomposability of the primes" (excerpts only):
Theorem `thm:main` (Two infinite summands), Lemma `lem:finite-factor` (Finite summands),
and the introduction's "In particular ..." sentence.
-/

namespace ReaderA2

/-- The source's `ℕ₀ = {0,1,2,…}`: Lean's `ℕ` (which contains 0). -/
abbrev N0 : Type := ℕ

/-- `𝒫`, the set of positive primes (as a subset of `ℕ₀`). -/
def P : Set N0 := {p | Nat.Prime p}

/-- `A + B = {a + b : a ∈ A, b ∈ B}`. -/
def sumset (A B : Set N0) : Set N0 := {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- Symmetric difference `C △ D = (C \ D) ∪ (D \ C)`. -/
def symmDiffSet (C D : Set N0) : Set N0 := (C \ D) ∪ (D \ C)

/-- Two subsets of `ℕ₀` are asymptotically equal if their symmetric difference is finite. -/
def AsymptoticallyEqual (C D : Set N0) : Prop := (symmDiffSet C D).Finite

/-- "`C` has at least two elements" (`|C| ≥ 2`), stated without any cardinal function. -/
def AtLeastTwo (C : Set N0) : Prop := ∃ x ∈ C, ∃ y ∈ C, x ≠ y

/-- "Composite": an integer `n > 1` that is not prime (so `0` and `1` are not composite). -/
def Composite (n : N0) : Prop := 1 < n ∧ ¬ Nat.Prime n

/-- Theorem `thm:main` (Two infinite summands): there do not exist two infinite sets
`A, B ⊆ ℕ₀` such that `(A + B) △ 𝒫` is finite. -/
theorem reading_thm_main :
    ¬ ∃ A B : Set N0, A.Infinite ∧ B.Infinite ∧ (symmDiffSet (sumset A B) P).Finite := sorry

/-- Lemma `lem:finite-factor` (Finite summands): if `A, B ⊂ ℕ₀` have at least two elements
each and `A + B` agrees with `𝒫` outside a finite set, then both `A` and `B` are infinite. -/
theorem reading_lem_finite_factor (A B : Set N0) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (hagree : ∃ F : Set N0, F.Finite ∧ ∀ n, n ∉ F → (n ∈ sumset A B ↔ n ∈ P)) :
    A.Infinite ∧ B.Infinite := sorry

/-- Introduction: "if `|A|,|B| ≥ 2` and `A+B` contains every sufficiently large prime, then it
contains infinitely many composite numbers." -/
theorem reading_intro_in_particular (A B : Set N0) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (hprimes : ∃ N : N0, ∀ p : N0, p ∈ P → N ≤ p → p ∈ sumset A B) :
    {n | n ∈ sumset A B ∧ Composite n}.Infinite := sorry

/-
Ambiguities and choices.

* `ℕ₀`: Lean's `ℕ` (it contains 0, as the source's `ℕ₀ = {0,1,2,…}` does). `A, B ⊆ ℕ₀` is
  therefore just `A B : Set ℕ`. The Lemma writes `A,B ⊂ ℕ₀`; I read `⊂` as plain inclusion
  (the same as `⊆` elsewhere), not proper inclusion: a proper-subset requirement would be
  pointless here (and `A = ℕ₀` is not excluded by anything else), so no extra hypothesis.
* "positive primes" `𝒫`: `{p | Nat.Prime p}`. Every natural prime is positive, so
  "positive" is automatic in `ℕ`; it only rules out negative associates in `ℤ`.
* `A + B`: defined directly as `{n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}` (not Mathlib's pointwise
  instance, to keep everything written from the source).
* Symmetric difference: `(C \ D) ∪ (D \ C)`, written by hand (equal to Mathlib's `symmDiff`).
* "infinite" / "finite": Mathlib's `Set.Infinite` / `Set.Finite` (no cardinalities used).
* `|A|, |B| ≥ 2` / "at least two elements": `∃ x ∈ A, ∃ y ∈ A, x ≠ y`. This avoids
  `Set.ncard`, which is 0 (a junk value) for infinite sets and would wrongly exclude infinite
  `A`. (`2 ≤ A.encard` would be an equivalent alternative.)
* "agrees with 𝒫 outside a finite set" (Lemma): there is a finite `F ⊆ ℕ₀` such that every
  `n ∉ F` satisfies `n ∈ A + B ↔ n ∈ 𝒫`. This is equivalent to `(A + B) △ 𝒫` finite (take
  `F` = the symmetric difference), i.e. to `AsymptoticallyEqual (A+B) 𝒫`; I kept the
  source's wording in the statement. `thm:main` uses the symmetric-difference form literally.
* "There do not exist two infinite sets A, B" (thm:main): `¬ ∃ A B, A.Infinite ∧ B.Infinite ∧ …`.
  "two" is read as "a pair (A, B)", not as requiring `A ≠ B`; requiring distinctness would only
  weaken the theorem, and the source's use (contradicting a counterexample whose summands may
  coincide) needs the pair reading.
* "contains every sufficiently large prime": `∃ N, ∀ p ∈ 𝒫, N ≤ p → p ∈ A + B`.
* "composite": the usual meaning in `ℕ₀`: `n > 1` and `n` not prime (so `0` and `1`, which
  are neither prime nor composite, are excluded). The source never defines the word; its use
  ("eventual exclusion of composite sums" as the complement of "eventual coverage of the
  primes") matches the standard meaning. Since only finitely many naturals (0 and 1) are
  non-prime but not composite, "infinitely many composite elements" is equivalent to
  "infinitely many non-prime elements" here, so the choice does not change the content.
* "contains infinitely many composite numbers": the set `{n ∈ A + B | Composite n}` is
  `Set.Infinite`.
* The introduction's sentence does not assume `A`, `B` infinite; it allows any sets with at
  least two elements (it is the consequence of the full Ostmann theorem, `cor:ostmann`, not
  of `thm:main` alone), so no infiniteness hypothesis was added.
-/

end ReaderA2


namespace ReaderB2

/-- The source's set 𝒫 of positive primes, as a subset of ℕ₀ (modelled by `ℕ`). -/
def primesSet : Set ℕ := {p | p.Prime}

/-- The source's A + B = {a + b : a ∈ A, b ∈ B}. -/
def sumset (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- Symmetric difference of two sets. -/
def symDiff' (A B : Set ℕ) : Set ℕ := {n | (n ∈ A ∧ n ∉ B) ∨ (n ∈ B ∧ n ∉ A)}

/-- "At least two elements". -/
def AtLeastTwo (A : Set ℕ) : Prop := ∃ x ∈ A, ∃ y ∈ A, x ≠ y

/-- Composite: an integer > 1 that is not prime. -/
def IsComposite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- Theorem "Two infinite summands". -/
theorem reading_two_infinite_summands :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (symDiff' (sumset A B) primesSet).Finite := sorry

/-- Lemma "Finite summands". -/
theorem reading_finite_summands (A B : Set ℕ) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (h : (symDiff' (sumset A B) primesSet).Finite) : A.Infinite ∧ B.Infinite := sorry

/-- Introduction sentence. -/
theorem reading_intro_composite (A B : Set ℕ) (hA : AtLeastTwo A) (hB : AtLeastTwo B)
    (h : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → p ∈ sumset A B) :
    {n : ℕ | IsComposite n ∧ n ∈ sumset A B}.Infinite := sorry

/-
Ambiguities and choices.
* ℕ₀ is Lean's `ℕ`; "positive primes" is `Nat.Prime` (0 and 1 are not prime, so positivity is automatic).
* A + B is defined explicitly (`sumset`), not via pointwise instances.
* "asymptotically equal"/"agrees with 𝒫 outside a finite set": the symmetric difference is finite
  (`Set.Finite` of `symDiff'`), exactly as the source defines it.
* "infinite"/"finite": `Set.Infinite`/`Set.Finite`; no cardinality junk values.
* "have at least two elements" (|A| ≥ 2): two distinct elements exist (`AtLeastTwo`).
* In the Lemma, the source writes A,B ⊂ ℕ₀ (not ⊆); read as ordinary subset (no properness intended).
* "sufficiently large": ∃ N, every prime p ≥ N lies in A + B.
* "composite": the source does not define it; I take n > 1 and not prime (0 and 1 excluded).
  "infinitely many composite numbers" is that the set of composite elements of A + B is infinite.
* Intro sentence is stated as a standalone theorem for all A, B (not relying on the lemma/theorem).
-/

end ReaderB2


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

