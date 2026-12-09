import Mathlib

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
