# Closure writer briefs, round 8 (family 384, Corollary r:divisors) (run 2026-12-16T0827Z)

Frozen (OpenAI, rev d8a83e95f): `/home/claude/ext/oai/lean/ComparatorChallenges/HeckeArtin.lean`
(`OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `exists_artinLFunction`; read the whole file:
`IsLFunction` (meromorphic normal form on ℂ, Euler product `HasProd` on Re s > 1 with the factors in S omitted,
nonvanishing there), `RegularOffCriticalLine`, `HeckeCharacter` (continuous hom from the idèles, trivial on Kˣ,
finite order), `IsUnramifiedAt`, `HasHeckeEulerFactors` (formula for EVERY uniformizer), `HasArtinEulerFactors`
(formula for EVERY prime above and EVERY arithmetic Frobenius)). Readings (blind, committed):
`runs/2026-12-16T0827Z/O/heckeartin/{A,B,C}/reading.lean` (`ReaderHAA/B/C.reading_hecke`, `reading_artin`; B also
has `reading_hecke_omit`, `reading_hecke_exists`, `reading_artin_exists`). Prebuilt oleans in `/home/claude/w7`
(modules `ComparatorChallenges.HeckeArtin`, `Readings.HAA`, `Readings.HAB`, `Readings.HAC`). Imports allowed: Mathlib,
those four, and your own earlier closure modules of this round.

Target form of each closure (frozen ⇒ reading; the coverage gate peels hypotheses that are frozen statements):
```lean
theorem hecke_closes_B (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAB.reading_hecke
```
Common tool you will need: if f is meromorphic on ℂ (or on an open connected set containing Re s > 1) and agrees
with the frozen L on Re s > 1, then `meromorphicOrderAt f s = meromorphicOrderAt L s` everywhere there (identity
theorem for meromorphic functions on a connected set: search Mathlib, `MeromorphicOn.eqOn_of_preconnected_of_...`,
`meromorphicOrderAt_congr`, `Filter.EventuallyEq`), and at a strip point off the line L is analytic and nonzero
(`RegularOffCriticalLine`), so its order is 0. Uniqueness of `HasProd` limits (`HasProd.unique`) identifies the two
Euler products once the factors agree.

If a reading turns out not to follow from the frozen statement (a reader's definitions differ in a way the frozen
statement does not cover, e.g. a stronger claim or a different object), STOP on that claim and say exactly why: that
is a finding candidate, not a failure. Prove it in Lean if you can (a witness), else describe the gap precisely.

Compile: `cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh /home/claude/w7
<Module> <absolute path>`; end each file with `#print axioms` of each closure theorem. Standard axioms only, no
`sorry` in closure theorems (named `sorry` lemmas allowed only in an unfinished file, listed in your reply).
Budget about 90 minutes. Do not git commit. Reply: file paths, compile results, axioms lines, what remains, and any
claim that does not follow (with the reason).

## Writer H (Hecke): `closure/Hecke.lean`, module `Closure.HAHecke`, namespace `TargetO.HAHecke`
Close `reading_hecke` for B and C (and `reading_hecke_omit`, `reading_hecke_exists` for B), then A. Bridges: B's and
C's characters (continuous maps from Mathlib's idèle group / idèle class group) to the frozen `HeckeCharacter`;
their ramification and uniformizer choices against `IsUnramifiedAt` and `HasHeckeEulerFactors.formula` (it holds for
every uniformizer). Reader A uses ray class characters on ideals (A's file explains); A's claim also asserts
existence of a continuation. For A you need, from a ray class character, an idèle class character of finite order
with the same Euler factors at primes not dividing the modulus, and the primes dividing the modulus handled by
omitting their factors (the frozen statement allows any finite S): if that construction is out of reach in the
budget, say exactly which step.

## Writer R (Artin): `closure/Artin.lean`, module `Closure.HAArtin`, namespace `TargetO.HAArtin`
Close `reading_artin` for A, B, C (and `reading_artin_exists` for B). Bridges: each reader's Galois group, inertia,
Frobenius (C defines Frobenius and inertia by hand, and its Euler factor is det(1 − t ρ(σ)P) on all of V with P
the projector onto inertia invariants: equal to the determinant on V^I when ρ(σ) preserves V^I), choices of primes
above (the frozen D is independent of every choice); A requires its factor for every choice and asserts existence of
a continuation.
