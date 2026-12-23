# Run 2026-12-23T0227Z

Scheduled. LOCK taken at 02:35Z (run 0027Z had released it).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: part 2 (the system on AI science it did not produce: OpenAI's claimed proof that Ш(E/ℚ) is finite for every elliptic curve over ℚ) and part 3 (a judgment link turned into Lean facts, then removed from the claim's path).

**What a scientist can now trust without checking, that they could not before:** that reader A's blind statement of "Ш(E/ℚ) is finite for every elliptic curve E/ℚ" (textbook local condition, written without seeing OpenAI's files) is a theorem with standard axioms, proved from OpenAI's library (`OAI.NumberTheory.ShaFiniteness.main`) with no unproved bridge (`O/sha/closure/ShaMainA.lean`, compiled at the pin on the O-shafin build of replay 51209908929). Run 0027Z had found that OpenAI's frozen comparator statement is the weaker decomposition-group form and left every reading open behind the named bridge `LocalInj`. This run found that OpenAI's library states and proves the textbook form itself (`MainStatement`, local points in `E(ℚ̄_v)`), next to the comparator; the comparator is derived from it.

**Weakest unchecked step:** for the O176 ShaFiniteness verdict, readers B and C are not yet closed from `main` (B's local points use another `ℚ`-algebra structure on `ℚ̄_v` than OpenAI's, see Not done), and the second kernel has not finished on O-shafin (leanchecker job 158250066170 running; nanoda passed). For the frozen comparator statement on its own: `LocalInj`, now reduced to `DivMod` and `DivAlg` (below).

Environment: repository reachable; no `add_repo` tool in this session (the working copy was already a clone). Before `start_run.sh` ran, a `git checkout main` plus `git reset --soft origin/main` left the stale local tree staged; it was stashed (reversible), not reset. `start_run.sh` with `nohup`. elan installed; pin environment (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/ext/pin` from a two-file stub and `lake exe cache get`. CI through `gh api`.

## Bottleneck

STATE step 1: no ShaFiniteness reading was closed from anything; each needed transport pieces T1-T3 and the bridge `LocalInj` (T4).

## What we did

1. **CI read by job ID.** Replay 51209908929: O-shaav PASSED (match, standard axioms, nanoda; job 158174010818), O-shafin PASSED (match, standard axioms, nanoda 69,592,354 export lines; job 158174010849); their leanchecker jobs 158250066170 and 158250066180 still running at 03:30Z. Judge 51218424294 (run 0027Z's final commit): checked (strict) and all eight kernel shards success; work job still running at 03:08Z.
2. **T1 + T2, general** (`O/sha/closure/DecConj.lean`, Mathlib only): for any base field, any two isomorphic fields and any embeddings of algebraic closures, the images of the absolute Galois groups are conjugate (`exists_conj`), so a crossed homomorphism is principal on one image iff on the other (`locTriv_iff`, `locTriv_map_iff` for Mathlib's `absoluteGaloisGroup.map`).
3. **T3 for all three readers** (`ShaTrans{A,B,C}.lean`): the frozen Sha (crossed form, `ShaH1.NFCrossedSha`) maps onto each reader's `ShaDec`, place by place through Mathlib's `ringEquivRealOfIsReal` and `Padic.adicCompletionEquiv`; so each reading is closed from OpenAI's theorem CONDITIONAL on `LocalInj` only (`readerX_of_localInj`), and from the frozen statement as a hypothesis (`readerX_of_frozen`). Developed against the O-shaav build with a stub for the one missing definition while O-shafin built; final compile on the O-shafin build, fresh scratch (`compile_at_pin.txt`).
4. **T4** (`LocalInjRed.lean`, reader A's terms): `LocalInj K` follows from `OrbitTors` (a point with algebraic Galois differences has a multiple in E(K) + E(ℚ̄)), `DivMod` (E(K) = n·E(K) + E(ℚ̄)) and `DivAlg` (division points of algebraic points are algebraic). `OrbitTors` is PROVED for every field (finite orbits from minimal polynomials, sum over the orbit). Open: `DivMod` (local analysis: density of algebraic points, openness of n·E(K)), `DivAlg` (needs the multiplication-by-n formula, absent from Mathlib at the pin: `mathlib_concept.py`, no division-polynomial multiplication theorem).
5. **The library's own statement** (PROMPT note of run 1227Z: read what the library states next to its headline). `read_olean.sh` on `OAI.NumberTheory.ShaFiniteness.Statement` printed `MainStatement`: `Sha E = ker (Galois.localization E)`, the localization `H¹(ℚ, E(Qbar)) → H¹(ℝ, E(ℝ̄)) × ∏_p H¹(ℚ_p, E(ℚ̄_p))` with local points over `AlgebraicClosure K` and the embedding `IsAlgClosed.lift`; `Qbar := AlgebraicClosure ℚ`; `main : MainStatement`, standard axioms. Probes (`rfl`): `Gal(Qbar/ℚ)` is `Field.absoluteGaloisGroup ℚ`, the point types agree, OpenAI's `Galois.embedding K` is reader A's `emb K`. **`ShaMainA.lean`: reader A's `Sha W` injects into OpenAI's `Sha W`; `readerA_of_main` is reader A's claim, standard axioms, no bridge.**
6. Manifest line O-shafin-h1 now carries the three readings and ten closure modules (before ShaMainA and LocalInjRed); coverage dispatched, 51234791742 (`COVERAGE_ONLY=1`).

## Measure

ShaFiniteness readings closed from OpenAI's library: 0 of 3 → 1 of 3 unconditionally (A), 3 of 3 conditional on `LocalInj`. `LocalInj`: one opaque bridge → two named statements (`DivMod`, `DivAlg`) plus one proved (`OrbitTors`).

## Not done

- Readers B and C from `main`: B's `Pts E L` puts the ℚ-structure of `AlgebraicClosure.instAlgebra` on `ℚ̄_v`, OpenAI's points use `DivisionRing.toRatAlgebra` (from `CharZero`), so the two base-changed curves are equal but not definitionally; the injection needs `Point.map` along the identity between the two structures. A first attempt is kept out of the repository (it did not compile).
- `DivMod`, `DivAlg`; second kernel on O-shafin; coverage 51234791742.

## Annex LIV

Observed: three runs (0827Z, 0027Z, this one until step 5) built comparison machinery around OpenAI's FROZEN comparator statement for Sha, while OpenAI's library had the textbook statement next to it all along; run 1227Z's PROMPT note says exactly this for BSD ("the library's internal statement is often stronger and closer to the blind readings"), but nothing made a run look before building. Root cause: the rule lived only as a working note, and `start_run.sh` printed the library tools only under "Mathlib lacks X" rows, not for rows whose readings stand behind a named bridge. Fix: PROMPT working note (before proving a bridge between a reading and a frozen statement, list the outside library's statements in the same namespace: `read_olean.sh <Module>.Statement`, or `ilean_refs.py` plus the decl list of every module whose name contains the family's name). Experiment: the next family with a named bridge records the library's statement list before the first bridge lemma.
