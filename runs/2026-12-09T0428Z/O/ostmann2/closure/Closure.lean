import Mathlib
import Readings.Ostmann2
import ComparatorChallenges.OstmannComplete
import ComparatorChallenges.OstmannPrimes

/-! # Target O, family O5, second challenge `OstmannComplete`: closures (run 2026-12-09T0428Z).

Frozen statements taken with `type_of%`, never retyped. Readings: `Readings.Ostmann2` (A Opus, B Sonnet, C Haiku).

* `thm:main` (two infinite summands): each reader's reading is EQUIVALENT to the frozen
  `OAI.Ostmann.twoInfiniteSummandsImpossible` (`A_main`, `B_main`, `C_main`).
* `lem:finite-factor` and the introduction's composite sentence: each follows from the frozen
  `OAI.Ostmann.inverseGoldbach` (`*_lemma`, `*_intro`).
* `inverseGoldbach`'s hand-written instance chain for `∆` is Mathlib's `symmDiff` on `Set ℕ`: its type is
  definitionally the already-audited `OAI.Ostmann.main` of `OstmannPrimes` (`inverseGoldbach_iff_main`, by `Iff.rfl`).
* Attacks on the frozen `TwoInfiniteSummandsImpossible`: its predicate is satisfiable and each `Infinite`
  hypothesis is necessary (`eventually_primes_witness`, `need_A_infinite`, `need_B_infinite`).
-/

open scoped Pointwise symmDiff

namespace TargetO.Ostmann2

open OAI.Ostmann

/-- A finite set of naturals lies below some bound. -/
theorem exists_bound {s : Set ℕ} (hs : s.Finite) : ∃ N, ∀ n, N ≤ n → n ∉ s := by
  obtain ⟨N, hN⟩ := hs.bddAbove
  exact ⟨N + 1, fun n hn hmem => by have := hN hmem; omega⟩

/-- The frozen `EventuallyPrimeSumset` is "the symmetric difference with the primes is finite". -/
theorem eventually_iff (A B : Set ℕ) :
    EventuallyPrimeSumset A B ↔ {n | ¬ (n ∈ A + B ↔ n.Prime)}.Finite := by
  constructor
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    by_contra h
    exact hn (hN n (by simp at h ⊢; omega))
  · intro h
    obtain ⟨N, hN⟩ := exists_bound h
    exact ⟨N, fun n hn => by have := hN n hn; simpa using this⟩

theorem mem_add_iff (A B : Set ℕ) (n : ℕ) : n ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
  simp [Set.mem_add]

/-! ## `thm:main` -/

theorem A_main : (type_of% @twoInfiniteSummandsImpossible) ↔ (type_of% @ReaderA2.reading_thm_main) := by
  have key : ∀ A B : Set ℕ, (ReaderA2.symmDiffSet (ReaderA2.sumset A B) ReaderA2.P).Finite ↔
      EventuallyPrimeSumset A B := by
    intro A B
    rw [eventually_iff]
    have hs : ReaderA2.sumset A B = A + B := by ext n; simp [ReaderA2.sumset, Set.mem_add]
    apply Iff.of_eq; congr 1; ext n
    rw [hs]; simp only [ReaderA2.symmDiffSet, ReaderA2.P, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
    tauto
  constructor
  · rintro h ⟨A, B, hA, hB, hf⟩; exact h A B hA hB ((key A B).mp hf)
  · intro h A B hA hB he; exact h ⟨A, B, hA, hB, (key A B).mpr he⟩

theorem B_main : (type_of% @twoInfiniteSummandsImpossible) ↔
    (type_of% @ReaderB2.reading_two_infinite_summands) := by
  have key : ∀ A B : Set ℕ, (ReaderB2.symDiff' (ReaderB2.sumset A B) ReaderB2.primesSet).Finite ↔
      EventuallyPrimeSumset A B := by
    intro A B
    rw [eventually_iff]
    have hs : ReaderB2.sumset A B = A + B := by ext n; simp [ReaderB2.sumset, Set.mem_add]
    apply Iff.of_eq; congr 1; ext n
    rw [hs]; simp only [ReaderB2.symDiff', ReaderB2.primesSet, Set.mem_setOf_eq]
    tauto
  constructor
  · rintro h ⟨A, B, hA, hB, hf⟩; exact h A B hA hB ((key A B).mp hf)
  · intro h A B hA hB he; exact h ⟨A, B, hA, hB, (key A B).mpr he⟩

theorem C_main : (type_of% @twoInfiniteSummandsImpossible) ↔ (type_of% @ReaderC2.reading_main) := by
  have key : ∀ A B : Set ℕ, (ReaderC2.symDiff' (ReaderC2.sumSet A B) ReaderC2.posPrimes).Finite ↔
      EventuallyPrimeSumset A B := by
    intro A B
    rw [eventually_iff]
    apply Iff.of_eq; congr 1; ext n
    simp only [ReaderC2.symDiff', ReaderC2.sumSet, ReaderC2.posPrimes, mem_add_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨⟨a, ha, b, hb, rfl⟩, hp⟩ | ⟨hp, hn⟩)
      · exact fun h => hp (h.mp ⟨a, ha, b, hb, rfl⟩)
      · exact fun h => hn (by obtain ⟨a, ha, b, hb, e⟩ := h.mpr hp; exact ⟨a, ha, b, hb, e.symm⟩)
    · intro h
      by_cases hs : ∃ a ∈ A, ∃ b ∈ B, a + b = n
      · left; obtain ⟨a, ha, b, hb, e⟩ := hs
        exact ⟨⟨a, ha, b, hb, e.symm⟩, fun hp => h ⟨fun _ => hp, fun _ => ⟨a, ha, b, hb, e⟩⟩⟩
      · right
        refine ⟨?_, fun ⟨a, ha, b, hb, e⟩ => hs ⟨a, ha, b, hb, e.symm⟩⟩
        by_contra hp; exact h ⟨fun x => absurd x hs, fun x => absurd x hp⟩
  constructor
  · rintro h ⟨A, B, hA, hB, hf⟩; exact h A B hA hB ((key A B).mp hf)
  · intro h A B hA hB he; exact h ⟨A, B, hA, hB, (key A B).mpr he⟩

/-! ## `inverseGoldbach` is the audited `OstmannPrimes` statement -/

theorem inverseGoldbach_iff_main : (type_of% @inverseGoldbach) ↔ (type_of% @OAI.Ostmann.main) := Iff.rfl

/-- `inverseGoldbach` in plain form: for nontrivial `A`, `B`, the set where `A + B` and the primes disagree is
infinite. -/
theorem ig_plain (hig : type_of% @inverseGoldbach) (A B : Set ℕ) (hA : A.Nontrivial) (hB : B.Nontrivial) :
    {n | ¬ (n ∈ A + B ↔ n.Prime)}.Infinite := by
  have h := hig A B hA hB
  convert h using 1
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_symmDiff, sumset, primes]
  tauto

theorem nontrivial_of {X : Set ℕ} (h : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) : X.Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h; exact ⟨x, hx, y, hy, hxy⟩

/-! ## `lem:finite-factor`: its hypotheses are inconsistent by `inverseGoldbach` -/

theorem lemma_core (hig : type_of% @inverseGoldbach) (A B : Set ℕ) (hA : A.Nontrivial) (hB : B.Nontrivial)
    (F : Set ℕ) (hF : F.Finite) (hag : ∀ n, n ∉ F → (n ∈ A + B ↔ n.Prime)) : False :=
  ig_plain hig A B hA hB (hF.subset fun n hn => by by_contra h; exact hn (hag n h))

theorem A_lemma : (type_of% @inverseGoldbach) → (type_of% @ReaderA2.reading_lem_finite_factor) := by
  rintro hig A B hA hB ⟨F, hF, hag⟩
  exact (lemma_core hig A B (nontrivial_of hA) (nontrivial_of hB) F hF fun n hn => by
    have := hag n hn; simpa [ReaderA2.sumset, ReaderA2.P, mem_add_iff] using this).elim

theorem B_lemma : (type_of% @inverseGoldbach) → (type_of% @ReaderB2.reading_finite_summands) := by
  intro hig A B hA hB hf
  refine (lemma_core hig A B (nontrivial_of hA) (nontrivial_of hB) _ hf fun n hn => ?_).elim
  simp only [ReaderB2.symDiff', ReaderB2.sumset, ReaderB2.primesSet, Set.mem_setOf_eq, not_or,
    not_and, not_not] at hn
  rw [mem_add_iff]; exact ⟨fun h => hn.1 h, fun h => hn.2 h⟩

theorem C_lemma : (type_of% @inverseGoldbach) → (type_of% @ReaderC2.reading_finite_factor) := by
  rintro hig A B hA hB ⟨F, hF, hag⟩
  refine (lemma_core hig A B (nontrivial_of hA) (nontrivial_of hB) F hF fun n hn => ?_).elim
  have := hag n hn
  simp only [ReaderC2.sumSet, ReaderC2.posPrimes, Set.mem_setOf_eq] at this
  rw [mem_add_iff]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩; exact this.mp ⟨a, ha, b, hb, e.symm⟩
  · intro hp; obtain ⟨a, ha, b, hb, e⟩ := this.mpr hp; exact ⟨a, ha, b, hb, e.symm⟩

/-! ## The introduction's composite sentence -/

/-- Core: nontrivial `A`, `B` with every large prime in `A + B` have infinitely many composite sums. -/
theorem intro_core (hig : type_of% @inverseGoldbach) (A B : Set ℕ) (hA : A.Nontrivial) (hB : B.Nontrivial)
    (N : ℕ) (hN : ∀ p, p.Prime → N ≤ p → p ∈ A + B) :
    {n | n ∈ A + B ∧ 1 < n ∧ ¬ n.Prime}.Infinite := by
  have h := ig_plain hig A B hA hB
  intro hfin
  apply h
  refine ((hfin.union (Set.finite_lt_nat (N + 2)))).subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_cases hlt : n < N + 2
  · exact Or.inr hlt
  · left
    by_cases hs : n ∈ A + B
    · exact ⟨hs, by omega, fun hp => hn ⟨fun _ => hp, fun _ => hs⟩⟩
    · exact absurd ⟨fun x => absurd x hs, fun hp => hN n hp (by omega)⟩ hn

theorem A_intro : (type_of% @inverseGoldbach) → (type_of% @ReaderA2.reading_intro_in_particular) := by
  rintro hig A B hA hB ⟨N, hN⟩
  have := intro_core hig A B (nontrivial_of hA) (nontrivial_of hB) N fun p hp hle => by
    have := hN p hp hle; simpa [ReaderA2.sumset, mem_add_iff] using this
  refine this.mono fun n hn => ?_
  obtain ⟨h1, h2, h3⟩ := hn
  exact ⟨by simpa [ReaderA2.sumset, mem_add_iff] using h1, h2, h3⟩

theorem B_intro : (type_of% @inverseGoldbach) → (type_of% @ReaderB2.reading_intro_composite) := by
  rintro hig A B hA hB ⟨N, hN⟩
  have := intro_core hig A B (nontrivial_of hA) (nontrivial_of hB) N fun p hp hle => by
    have := hN p hp hle; simpa [ReaderB2.sumset, mem_add_iff] using this
  refine this.mono fun n hn => ?_
  obtain ⟨h1, h2, h3⟩ := hn
  exact ⟨⟨h2, h3⟩, by simpa [ReaderB2.sumset, mem_add_iff] using h1⟩

theorem C_intro : (type_of% @inverseGoldbach) → (type_of% @ReaderC2.reading_intro_composite) := by
  rintro hig A B hA hB ⟨N, hN⟩
  have := intro_core hig A B (nontrivial_of hA) (nontrivial_of hB) N fun p hp hle => by
    obtain ⟨a, ha, b, hb, e⟩ := hN p hp hle; exact (mem_add_iff A B p).mpr ⟨a, ha, b, hb, e.symm⟩
  refine this.mono fun n hn => ?_
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨a, ha, b, hb, e⟩ := (mem_add_iff A B n).mp h1
  exact ⟨⟨a, ha, b, hb, e.symm⟩, h2, h3⟩

/-! ## Attacks on the frozen `TwoInfiniteSummandsImpossible` -/

/-- The predicate is satisfiable: `{0} + primes` is exactly the primes. -/
theorem eventually_primes_witness : EventuallyPrimeSumset {0} {p | p.Prime} :=
  ⟨0, fun n _ => by simp [Set.mem_add]⟩

/-- Dropping `A.Infinite` makes the statement false (`A = {0}`, `B = primes`). -/
theorem need_A_infinite :
    ¬ ∀ A B : Set ℕ, B.Infinite → ¬ EventuallyPrimeSumset A B :=
  fun h => h {0} {p | p.Prime} Nat.infinite_setOf_prime eventually_primes_witness

/-- Dropping `B.Infinite` makes the statement false (`A = primes`, `B = {0}`). -/
theorem need_B_infinite :
    ¬ ∀ A B : Set ℕ, A.Infinite → ¬ EventuallyPrimeSumset A B :=
  fun h => h {p | p.Prime} {0} Nat.infinite_setOf_prime ⟨0, fun n _ => by simp [Set.mem_add]⟩

end TargetO.Ostmann2

#print axioms TargetO.Ostmann2.A_main
#print axioms TargetO.Ostmann2.B_main
#print axioms TargetO.Ostmann2.C_main
#print axioms TargetO.Ostmann2.inverseGoldbach_iff_main
#print axioms TargetO.Ostmann2.A_lemma
#print axioms TargetO.Ostmann2.B_lemma
#print axioms TargetO.Ostmann2.C_lemma
#print axioms TargetO.Ostmann2.A_intro
#print axioms TargetO.Ostmann2.B_intro
#print axioms TargetO.Ostmann2.C_intro
#print axioms TargetO.Ostmann2.need_A_infinite
#print axioms TargetO.Ostmann2.need_B_infinite
