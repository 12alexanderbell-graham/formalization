# Run 2026-12-24T2027Z

Scheduled. Lock holder from 20:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): pieces (t4) and (t5) of reader A's Ш transport,
so reader A's Ш claim is now derived from OpenAI's frozen theorem, and the cause of the kernel memory failures that
stopped the last two runs.

**What a scientist can now trust without checking, that they could not before:** that a second blind reader's
statement of the Ш claim of OpenAI's function-field BSD, reader A's (finiteness of the Tate–Shafarevich group of every
abelian variety over every global function field, written over an abstract field `K` with continuous Galois
cocycles, not over a curve), follows from OpenAI's frozen `TheoremA` at universe 0: **`FFBSDShaA.reading_ffbsd_sha_A`**,
through the model curve of runs 1427Z-1627Z and the injection of reader A's Ш into reader B's Ш over ANY reader-B curve
(**`FFBSDShaT4.shaMap_injective`**, **`finite_sha_of`**). Readers A and B, written by different models from the brief
alone, now both close on the Ш part at universe 0. 20 declarations, axioms `[propext, Classical.choice, Quot.sound]`
(`O/ffbsd/sha/axioms.txt`); compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the
O-ffbsd-b build of 51639278259; the local coverage check reports reader A's Ш claim **UNIVERSE-SPECIALIZED** (proved
at universe 0 only), the same status as reader B's; CI coverage-only 51669449773 dispatched at 642aff1c.

**Weakest unchecked step behind it:** the universe: reader A states the claim for `K : Type u`, OpenAI's `Base` is at
universe 0, so the claim is proved for `Type` only (row's open universe item, STATE step 4). For the row: readers A's
and C's rank claims, the leading claims (reader B's FALSE AS STATED, C's DEFECT, A's open), reader C's Ш (DEFECT). The
row stays **NOT DONE**.

## Environment

Repository reachable (session clone at origin/main; `add_repo` is not a tool of this session). Lean: elan by
`start_run.sh`; pin environment `/home/claude/ext/pin` (`pin_env.sh`); openai/math at 25d68c071 by sparse checkout;
O-ffbsd-b build fetched from 51639278259 (3,648 oleans, with run 1627Z's modules); run 1827Z's `FFBSDShaGen` compiled
here (47 s). 8 GB container, about 5 GB of it taken by the imports: bisection compiles ran one at a time under a small watchdog
(`/home/claude/ext/bis/c.sh`, not committed: peak memory and a time limit); ten of them were killed for memory (exit
137), every one a bisection step. CI working.

## CI read by run and job ID

1. Coverage-only 51656426557 (run 1827Z, at 5b158b6a), job 159675051842 `coverage (O-ffbsd-b)`: every module built,
   20 axiom lists, 0 non-standard; `COVERAGE 0/6` (504 closure theorems; reader B's Ш UNIVERSE-SPECIALIZED), as expected.
2. Judge 51639518238 (6f4caaf0, run 1627Z's final commit): every job green but `work` (job 159618699605, still running
   at 21:26Z). Judge 51657613412 (a5377067, run 1827Z's final commit): nanoda and leanchecker shards green, `work`
   pending.
3. Coverage-only 51668668738 (this run, at 5b1daa04) cancelled for 51669449773 (642aff1c, with `FFBSDShaA`).

## Work

1. **Bisection of run 1827Z's `drafts/KsepK.lean`** (one compile at a time): `ksK` … `globalK_apply` pass; `globalK_gal`
   is killed, and passes with `debug.skipKernelTC` (the kernel). Within it, the step is `show galAct … _ = ptMap … _
   from rfl` on a large point; the same equation as a lemma over a VARIABLE point passes at once. With that lemma the
   next rewrite (`← ptsEquiv_push`) is killed: retyping at `Ksep D` alone does not remove the cost.
2. **The mechanism** (read in Lean's kernel source at v4.34.1, `type_checker.cpp`, and measured): the kernel compares
   arguments only at constants with regular hints; at abbreviations and projections (`DFunLike.coe`, `HSub.hSub`) it
   unfolds both sides, and an application of a projection is reduced before arguments are compared. `term_diff`
   (extended to print differing proofs) showed the remaining differences: reader B's auxiliary
   `ReaderFFBSDB.GK._proof_3 D` (Lean abstracts proofs out of a definition's body and reuses them) where our
   elaboration has `AlgebraicClosure.instIsScalarTower D.K`, inside the `Algebra D.K (Ksep D)` instance, 13 places; and
   `Additive.sub` (reader B) against `SubNegMonoid.toSub` (from `map_sub`).
3. **(t4) checked** (`O/ffbsd/sha/ShaT4.lean`, 19 declarations): computations over an arbitrary field `L`
   (`cocG`, `isCocycle_cocG`, `cob_cocG`, `cob_of_cocG`); over a reader-B curve `isCocycle_cocB` as an `exact` at
   `IsCocycle`, `locTriv_cocB` through the regular wrappers `appR`/`subR` and two separate `rfl`s (one `exact` across
   both was still killed; each alone passes), `shaMap`, `shaMap_injective` (reader B's relation's equivalence proved
   from its own term, `eqvGen_rel`), `finite_sha_of`. Every compile of the final file: 20-30 s.
4. **(t5) checked** (`O/ffbsd/sha/ShaA.lean`): `reading_ffbsd_sha_A`, reader A's statement at universe 0, from
   `exists_sepT`, `modelBase`, `placeOfX`, `complK`, `complK_toKv`, `nonempty_localEmb` and
   `FFBSDShaB.reading_ffbsd_sha_B`; one compile, 56 s. Local `COVERAGE` (pin_compile.sh): reader A's Ш matched,
   UNIVERSE-SPECIALIZED.

## Annex LIV

Pattern: runs 1627Z and 1827Z lost most of their time to exit 137 on statements that elaborate, and 1827Z's note
named one cause (two spellings of `K^sep`). Root cause found this run (above); PROMPT working note rewritten as the
mechanism and six remedies, each measured here; `scripts/external/term_diff.lean` now prints differing proofs
(`PROOFDIFF`), the difference no earlier tool showed; `appR`/`subR` are a general tool (`validation/TOOLS.md`).
Experiment for later runs: does the note's recipe (generic field, regular wrappers, split `rfl`s) keep every closure
of readers A and C (rank claims) free of exit 137? Evaluation of run 1827Z's experiment (a): retyping at `Ksep D` does
NOT pass the kernel by itself (negative; it removes the spelling difference, not the proof constants).

## Next step

See `STATE.md`, "Exact next step".
