# Run 2026-12-02T0428Z (external test long run: target O, O71/O76/O78 closures, O79–O87)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics it did not make, and what its gates
catch). Nine more families of OpenAI's 6 October release were read blind by three readers (Opus, Sonnet, Haiku) and,
where Mathlib allowed, closed in Lean against the frozen statements: weakly reversible mass-action systems (O79, 3/3,
**DONE**), exponential decay of the 2-D classical O(n) spin system for n ≥ 3 at every temperature (O80, 3/3; replay job
passed, one leanchecker shard pending), the cotype–cotype conjecture under AP (O81, 3/3, **DONE**), Riesz-transform
rectifiability in higher codimension (O82, 3/3), the smooth metric with no local isometric immersion (O83, read;
blocked), symmetric semialgebraic domains (O84, read; blocked), sharp thresholds (O85, 3/3), finite congruence lattices
(O86, read), and the square-root degree bound (O87, 3/3, both displays). Earlier families finished: O78 **DONE**
(readers A and B closed; replay PASSED), O76 closed 3/3 (replay running), O71 reader A closed through a new general
isomorphism. No mismatch between a frozen statement and its manuscript's theorem was found in these families; the
gaps are coverage gaps (corollaries without a Lean statement) and two definition bridges Mathlib lacks.

**What can a scientist now trust without checking it themselves, that they could not before?** That the Lean
statements OpenAI gives for O78, O79 and O81 say what the manuscripts' main theorems say (each blind reading proved to
follow from the frozen statement, the proofs replayed at OpenAI's pin by two independent kernels); for O80 the same up
to one leanchecker shard: the frozen statement is the volume-uniform, all-temperature exponential decay for n ≥ 3 that
the manuscript claims (Polyakov's prediction), and its 12,907-line proof passed the match, axiom and nanoda checks.

**Weakest unchecked step:** the statement-level verdicts rest on what the readers wrote from excerpts: each excerpt
was chosen by the orchestrator (the main theorem and the definitions it uses), so a claim stated only elsewhere in a
manuscript is not read. And DONE is statement level: whether the manuscripts' proofs are the ones in Lean is not
asked; the Lean proofs are what is checked.

## Start
- 04:28Z. Clone present (`add_repo` not exposed in this session; push works). `scripts/start_run.sh`: elan 4.35.0,
  Mathlib cache, commit-msg hook. No `LOCK`; `EXTERNAL_LOCK` released by run 0028Z with target O open, so this run took
  the external test as the long run (PROMPT 11) and wrote `EXTERNAL_LOCK` (8e370c2), heartbeat refreshed with each push.
- Env: repo ok, local Lean ok, CI working but congested (the Lean judge of run 0228Z's push, 46801840503, still
  pending at the end: it competes with the external replays for runners).

## Bottleneck
Target O (queue: R done, O, then M): the open closures of O71 (Mathlib gap), O76 (none attempted), O78 (readers A, B),
then the next unread families smallest first (149, 215, 326 as run 0028Z named, then 081, 334, 058, then 186, 206, 192).
Yes on each → its family can be DONE; no → the exact blocker.

## What we did
1. **O78** readers A and B closed (`O/entropy/closure/ClosureAB.lean`): transport along `EuclideanSpace.equiv`; under
   `Coverable` the frozen `sInf` covering number is the least size of a finite set of translates (`cov_pre`); for the
   two-sided conjecture a covering number of L° by aK° exists because a⁻¹K° ⊆ aK°. Replay PASSED (46811531044),
   drift none: **DONE**.
2. **O71 blocker fixed generally** (`O/foulkes/closure/SymPowIso.lean`): `Sym[K]^n M ≃ₗ` the span of n-fold products in
   `SymmetricAlgebra K M` for any module over a field, with `symLift`, `symMap`, `symCongr` (Mathlib has none of these).
   Injectivity through `equivMvPolynomial` of a basis: a degree-n monomial is sent back to `⨂ₛ (b ∘ f)` for any
   listing f of its variables, and two listings differ by a permutation (`exists_perm_of_card_fiber`). Reader A closed
   (`ClosureA.lean`); readers B and C still need the averaging identification.
3. **O76** closed 3/3 (`O/naimark/closure/Closure.lean`): the frozen norm-one state rescaled by τ(1) > 0; set ideals as
   `TwoSidedIdeal`s; irreducibility and intertwining forms; "not K(H)" proved for every universe from unital +
   infinite-dimensional (φ(1) fixes every rank-one operator, so id is compact, H finite-dimensional by Riesz).
4. **O79–O81** (brief 4f44b2b, readings alone 1d0a1ab): mass-action 3/3 (a reader's one-sided solution continued by its
   tangent line is a frozen two-sided solution), classical O(n) 3/3 (unordered neighbour edges ↔ positively oriented
   edges; Gibbs density ↔ quotient), cotype 3/3 (sign conventions, `max K 0`, s = 0). Replays: O79, O81 PASSED.
5. **O82–O84** (brief 75cd223, readings 448bfb1): Riesz 3/3 (both quantifier forms; extension of the ball map by 0);
   O83 blocked (frozen `mfderiv` on an `Opens` subtype; no Mathlib bridge to `fderiv`, and the unfolding differs from
   the release pin); O84 not attempted (holomorphic rank theorem needed to compare smoothness notions).
6. **O85–O87** (brief cef804d, readings 512adf4): square-root degree 3/3, both displays (ℤˣ and `true ↦ +1` cubes
   carried to the frozen cube coefficient by coefficient); sharp thresholds 3/3 (`Sym2` edges ↔ two-element `Finset`s,
   commuting with vertex permutations; every μ_p equal, so the quantiles agree). O86 closures not attempted this run.
7. Pin drift of nine readings classified (`drift/CLASSIFICATION.md`): no meaning change. Annex LIV:
   `scripts/external/drift_fetch.sh` (LEDGER experiment).

## Measure
- Target O families DONE: +3 this run (O78, O79, O81); closures: O71 0 → 1/3 readers, O76 0 → 3/3, O78 1 → 3/3
  readers; nine new families read, six closed 3/3.
- Mathlib gaps turned into reusable proofs: 1 (`SymPowIso`); new recorded gaps: 2 (O83, O84).

## Next
For the run that takes over the external test (`STATE.md` 4g):
1. `python3 scripts/external/replay_status.py`: O-naimark, O-foulkes, O-classicalon (shard 1), O-riesz, O-isometric,
   O-symdomains, O-threshold, O-congruence, O-sqrtdeg. PASSED + closed + drift classified → DONE (O76, O80, O82, O85, O87).
   Drift of the six newest readings: `drift.yml` dispatched at 05:45Z; fetch with
   `scripts/external/drift_fetch.sh runs/<run>/drift/ci <run id>`.
2. O86 closures (algebras on any finite carrier vs `Fin size`, congruences, Γ_S via `SimpleGraph.fromRel` or
   `ReflTransGen` vs the frozen `EqvGen` of marked ordered pairs; both directions of an iff): readings in
   `runs/2026-12-02T0428Z/O/congruence/`. O-threshold was re-dispatched with its closure (O85 DONE when it passes).
3. O83's bridge lemma at the pin (`EXTERNAL_BLOCKERS.md`); O71 readers B and C (averaging Sym^a W ≅ (W^{⊗a})^{S_a}).
4. Earlier list unchanged: O77 conditional closure, O74 Theorem 1.2, drift proof-erasing fingerprint.
5. Next unread families smallest first by `family_map.py` (066 skipped as run 1428Z decided): 256, 143, 082 (index-checked
   only, never read at family level), then 012, 155, 188, 191, ….

## End
- All closures compiled locally against the frozen statements with this repository's Mathlib (`compile_closure.sh`),
  standard axioms; the binding checks are the replays at OpenAI's pin.
- `EXTERNAL_LOCK` released at the end.
