# Run 2026-12-24T1827Z

Scheduled. Lock holder from 18:32Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): piece (t3) of reader A's Ш transport, and the
diagnosis of why it could not be checked over the concrete model curve.

**What a scientist can now trust without checking, that they could not before:** that over ANY reader-B curve `D`
with a field isomorphism `e : D.K ≃+* K` and, at each place `x`, a reader-A place `w x` of `K` whose completion is
identified with `D.Kv x` compatibly with `e`, reader A's restriction of a global point along a local embedding `e'` is
reader B's `ptMap` along the induced embedding `sigmaG e'`, through reader A ↔ reader B point isomorphisms
(**`FFBSDShaGen.localE_locPush`**), and that the local Galois actions agree (**`localE_gal`**); that the Galois
isomorphism along a field isomorphism is continuous for the Krull topologies (**`continuous_galEquiv_symm`**), that
reader A's local embeddings exist (**`nonempty_localEmb`**) and that reader B's cohomology relation is an equivalence
(**`relB_equivalence`**). 20 declarations, axioms `[propext, Classical.choice, Quot.sound]`
(`O/ffbsd/sha/axioms.txt`); compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the
O-ffbsd-b build of 51633387163 plus run 1627Z's eight modules compiled here; CI coverage-only 51656426557 dispatched at
5b158b6a (expected `COVERAGE 0/6`).

**Weakest unchecked step behind it:** none inside these declarations. For the row: reader A's Ш claim is not closed;
what is left is (t4) the map of Ш, whose draft (`O/ffbsd/sha/drafts/ShaGenT4.lean`) elaborates but whose kernel check
runs out of memory, and (t5). The row stays **NOT DONE**.

## Environment

Repository reachable (session clone already at origin/main; `add_repo` is not a tool of this session). Lean: elan by
`start_run.sh`; pin environment `/home/claude/ext/pin` (`pin_env.sh`); openai/math at 25d68c071 by sparse checkout;
O-ffbsd-b build of 51633387163 (`fetch_build.sh`: it lacks run 1627Z's eight modules, compiled here in 4 minutes). The
container has 8 GB: thirteen compiles were killed (exit 137); the one bisected with `debug.skipKernelTC` (item 1) was
the kernel (below). CI working.

## CI read by run and job ID

1. Coverage-only 51639278259 (run 1627Z, at 186e2687), job 159617993109 `coverage (O-ffbsd-b)`: every module built, the
   eight new ones standard axioms (`FFCurveValEq` … `FFBSDLocalA`: 4, 3, 9, 33, 3, 21 … declarations, 0 non-standard),
   `COVERAGE 0/6` (489 closure theorems; reader B's Ш UNIVERSE-SPECIALIZED), exit 1 as expected.
2. Judge 51615366529 (6e4ba175, run 1427Z's final commit): every job green, `work` included.
3. Judge 51639518238 (6f4caaf0, run 1627Z's final commit): `work` still running at 19:57Z; every other job green.

## Work

1. **(t3) over the concrete model: the elaborator accepts it, the kernel does not.** Run 1627Z's open statement
   `localEquiv (locPush A e' P) = ptMap (sigmaOf e') (globalEquiv P)` was proved through a general square lemma
   (`ptsEquiv_push_push`, all ring maps explicit). Every closing step was killed (exit 137). Bisection: the rewrite steps
   and the elaboration of the instantiated lemma pass; `exact` of it fails; with `set_option debug.skipKernelTC true`
   the whole proof compiles in 28 s, so the elaborator's defeq check succeeds and the **kernel's** runs out of memory.
   A meta tactic comparing the two types term by term (now `scripts/external/term_diff.lean`) found them identical except that
   one side writes reader B's `Ksep D` where the other writes `SeparableClosure D.K` (26 places, all inside the
   `ptMap` application); instance paths were identical. Draft kept: `drafts/LocPushA_kernelOOM.lean`.
2. **(t3) over a variable curve: checked.** `sha/ShaGen.lean` restates run 1627Z's `FFBSDLocalA` objects for any `D`,
   `e`, `w`, `c`, `hc` (`kvsE`, `galvE`, `phiG`, `localE`, `localE_gal`, `sigmaG`, `sigmaG_ks`) and proves
   **`localE_locPush`** with reader B's `ptMap` stated at `L := SeparableClosure D.K`: with the statement at `Ksep D`
   the same proof was killed the same way even over a variable `D`; at `SeparableClosure D.K` it compiles in seconds.
3. **(t4) drafted, not checked.** `drafts/ShaGenT4.lean` (cocycle map `cocB`, `isCocycle_cocB`, `locTriv_cocB`,
   `shaMap`, `shaMap_injective`, `finite_sha_of`) elaborates; the kernel check of `isCocycle_cocB` runs out of memory
   (bisected to its last `rfl`, which equates `+` and `galAct` at `SeparableClosure D.K`, from
   `FFBSDTransA.globalEquiv_gal`, with the same at `Ksep D`, from reader B's `IsCocycle`), and so does `gK_gal` (the
   same theorem restated at `Ksep D` and proved by the old one). Three small `rfl` checks of the same kind pass
   (`ptMap` or `galAct` at the two types, applied or not): the cost is not the abbreviation alone.
4. **The retyping tried, not bisected.** `drafts/KsepK.lean` (`ksK`, `galK`, `phiK`, `globalK`, `globalK_gal` written
   natively at `Ksep D`, proofs copied from `FFBSDTransA`): its one compile, the run's last, was killed for memory.
   So the remedy in STATE's next step is untested; the next run bisects this file first.
5. **t5 drafted**: `drafts/ShaA_concrete.lean` holds reader A's universe-0 Ш claim from `exists_sepT`, `modelBase`,
   `FFBSDShaB.reading_ffbsd_sha_B` and the Ш injection; to be re-based on `FFBSDShaGen.finite_sha_of`.

## Annex LIV

The repeated pattern (runs 1627Z and this one: hours of exit 137 on statements that elaborate) is kernel cost, not
elaboration cost. PROMPT working note: bisect an exit 137 with `set_option debug.skipKernelTC true` first (diagnosis
only, never in a committed module); compare the two types term by term; state closure lemmas over a VARIABLE curve
(`D : CurveData`), not over a concrete model; never let one equation mix two spellings of the same type
(`Ksep D` / `SeparableClosure D.K`) in value positions; when an upstream lemma is typed with one spelling, retype the
objects natively with the other rather than proving the bridge by `rfl`. Experiment for a later run: does retyping
`ksEquiv`/`galEquiv`/`globalEquiv` at `Ksep D` let `drafts/ShaGenT4.lean` pass the kernel? (Its first attempt,
`drafts/KsepK.lean`, was killed for memory at the end of this run, not bisected: no evidence yet either way.)

## Next step

See `STATE.md`, "Exact next step".
