import Readings.ryser
import ComparatorChallenges.RyserCovering

/-!
# Target O, family ryser: what the fixed-prime challenge alone gives

`RyserCovering` (`OAI.RyserCoveringCounterexample.exists_prime_eventually_counterexampleRank`),
called F1, declares the same names as `RyserOddExtensions` in the same namespace, so the two cannot be
imported together; this file uses F1 alone.

F1 is weaker than Theorem 1.1 of the covering paper: it gives one prime `p` (with `5 < p` and
`p % 3 = 2`) and only prime exponents `n` past a threshold, not every large prime `s` and every large
odd `n`. The scope document says so. All of Theorem 1.1 is closed from `RyserOddExtensions` in
`Closure.lean`. Here F1 alone closes the refutation readings of reader A (the intersecting case of
Ryser's conjecture is false, and with it the conjecture).
-/

namespace TargetO.Ryser.FixedPrime

open Finset

theorem A_matching_one {V : Type} [Fintype V] {E : Finset (Finset V)}
    (h : ReaderA.IsIntersecting E) : ReaderA.MatchingNumberEq E 1 := by
  obtain ⟨⟨e, he⟩, hint⟩ := h
  refine ⟨⟨{e}, ⟨Finset.singleton_subset_iff.2 he, by simp⟩, by simp⟩, ?_⟩
  rintro c ⟨M, ⟨hME, hMd⟩, rfl⟩
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  obtain ⟨v, hva, hvb⟩ := hint a (hME ha) b (hME hb) hab
  exact Finset.disjoint_left.1 (hMd ha hb hab) hva hvb

theorem A_not_inter_of_rank {r : ℕ} (hr : 2 ≤ r)
    (h : OAI.RyserCoveringCounterexample.CounterexampleRank r) :
    ¬ ReaderA.RyserConjectureIntersecting := by
  intro hR
  obtain ⟨V, fin, dec, H, -, hne, ⟨part, hpu⟩, hint, ⟨C0, hC0⟩, -, hcov⟩ := h
  have hI : ReaderA.IsIntersecting H := by
    refine ⟨hne, fun e he f hf hef => ?_⟩
    obtain ⟨v, hv⟩ := hint e he f hf hef
    exact ⟨v, (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 hv).2⟩
  have hC : ReaderA.CoveringNumberEq H r := by
    obtain ⟨C, hC, hcard⟩ := Nat.sInf_mem
      (s := OAI.RyserCoveringCounterexample.coverCardinalities H) ⟨_, C0, hC0, rfl⟩
    refine ⟨⟨C, hC, hcard.trans hcov⟩, ?_⟩
    rintro c ⟨D, hD, rfl⟩
    have := Nat.sInf_le (s := OAI.RyserCoveringCounterexample.coverCardinalities H)
      (m := D.card) ⟨D, hD, rfl⟩
    unfold OAI.RyserCoveringCounterexample.coverNumber at hcov
    omega
  have := hR r hr V part H hpu hI r 1 hC (A_matching_one hI)
  push_cast at this
  omega

theorem some_rank_of_F1
    (hF : type_of% @OAI.RyserCoveringCounterexample.exists_prime_eventually_counterexampleRank) :
    ∃ r, 2 ≤ r ∧ OAI.RyserCoveringCounterexample.CounterexampleRank r := by
  obtain ⟨p, hp, -, -, N, hN⟩ := hF
  obtain ⟨n, hle, hn⟩ := Nat.exists_infinite_primes (max N 3)
  exact ⟨p ^ n + 1, by have := pow_pos hp.pos n; omega,
    hN n (le_of_max_le_left hle) hn (by have := le_of_max_le_right hle; omega)⟩

theorem closure_A_covering_inParticular_F1
    (hF : type_of% @OAI.RyserCoveringCounterexample.exists_prime_eventually_counterexampleRank) :
    type_of% @ReaderA.readingRyser_covering_inParticular := by
  obtain ⟨r, hr, h⟩ := some_rank_of_F1 hF
  exact A_not_inter_of_rank hr h

theorem closure_A_balanced_refutes_F1
    (hF : type_of% @OAI.RyserCoveringCounterexample.exists_prime_eventually_counterexampleRank) :
    type_of% @ReaderA.readingRyser_balanced_refutes := by
  have h := closure_A_covering_inParticular_F1 hF
  exact ⟨fun hR => h fun r hr V _ part E hpu _ t m ht hm => hR r hr V part E hpu t m ht hm, h⟩

end TargetO.Ryser.FixedPrime

#print axioms TargetO.Ryser.FixedPrime.closure_A_covering_inParticular_F1
#print axioms TargetO.Ryser.FixedPrime.closure_A_balanced_refutes_F1
