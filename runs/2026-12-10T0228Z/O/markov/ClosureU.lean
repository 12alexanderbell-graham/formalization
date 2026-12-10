import Readings.markov
import ComparatorChallenges.MarkovType
import Closure.Markov

/-! # Target O, family O101: reader B's Theorem 1.1 and characterization at every universe (run 2026-12-10T0228Z).

The statement-level sweep (48453830507, job `coverage (O-markov)`) reported `TargetO.Markov.closure_B` as
UNIVERSE-SPECIALIZED: run 2026-12-02T0828Z's closure instantiates both the frozen statement and reader B's
universe-polymorphic readings at `.{0}`, so it proves reader B's claims only for `X : Type`. Reader B states them for
`X : Type u`, and the frozen statement is universe-polymorphic too; the same proof works at every universe, since the
links `B_type` and `B_super` are themselves universe-polymorphic. Frozen statement taken with `type_of%`. -/

universe u

open OAI.MarkovSuperreflexivity

namespace TargetO.MarkovU

theorem closure_B_univ (hF : type_of% @hasNontrivialMarkovType_iff_hasEquivalentUCNorm.{u}) :
    (type_of% @ReaderB.reading_markov_thm1_1.{u}) ∧
      (type_of% @ReaderB.reading_markov_characterization.{u}) := by
  refine ⟨fun X _ _ _ p K hp hM => ?_, fun X _ _ _ => ?_⟩
  · rw [TargetO.Markov.B_super]
    exact (hF (X := X)).1 ⟨p, hp, K, (TargetO.Markov.B_type p K).1 hM⟩
  · rw [TargetO.Markov.B_super, ← hF]
    exact ⟨fun ⟨p, K, hp, hM⟩ => ⟨p, hp, K, (TargetO.Markov.B_type p K).1 hM⟩,
      fun ⟨p, hp, K, hM⟩ => ⟨p, K, hp, (TargetO.Markov.B_type p K).2 hM⟩⟩

end TargetO.MarkovU

#print axioms TargetO.MarkovU.closure_B_univ
