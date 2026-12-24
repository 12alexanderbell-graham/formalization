# Run 2026-12-24T2227Z

Scheduled. Lock holder from 22:33Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the local half of reader A's rank claim, i.e. that
reader A's blind definition of the local factors of the L-function (global Tate module, global Galois group, inertia
and Frobenius as restrictions of local elements) gives the same polynomials as reader B's local definition, which run
1027Z had already matched with OpenAI's.

**What a scientist can now trust without checking, that they could not before:** that two blind readers who wrote the
local factor `det(1 - Fr_v T | H¹(A_{K̄}, ℚ_ℓ)^{I_v})` of the function-field BSD L-function in two different ways
(reader A: `Hom_{ℤ_ℓ}(Hom(ℚ_ℓ/ℤ_ℓ, A(K^sep)), ℚ_ℓ)` with the global Galois group; reader B: a pinned `V_ℓ A(K_v^sep)` with
the local group) wrote the same polynomial at every place, for every choice of embedding and Frobenius:
**`FFBSDLocalPolyA.localPolyQl_eq`**, over any reader-B curve, with the pieces it rests on:
`FFBSDTateQZ.tateEquivA` (reader A's `T_ℓ A` is OpenAI's `TateModule`, `ℤ_ℓ`-linearly), `FFBSDH1A.h1Loc` (reader A's
`H¹` is reader B's local `H¹`), `FFBSDGalA.h1Loc_gal` (the Galois actions agree), `FFBSDRestrictA` (every
local Galois element restricts to a global one), `FFBSDInvA.inertiaInv_iff` (the inertia invariants agree), `FFBSDResidueA` and
`FFBSDResidueModelA` (the residue-field conditions and `#k(v) = q_x` agree on the curve built from `K`), and
`FFBSDRankSplitA.rank_iff_A` (reader A's rank conclusion splits into an order part and the convergence part).
45 declarations, axioms `[propext, Classical.choice, Quot.sound]` (one with fewer; `O/ffbsd/rankA/axioms.txt`),
compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the O-ffbsd-b build of
51669449773. Route: `O/ffbsd/rankA/RANK_A_ROUTE.md` (pieces (a1)-(a6) and the local half of (a7) done).

**Weakest unchecked step behind it:** none inside these statements (each is a Lean theorem at the pin); for reader A's
rank claim the remaining links are (a7)'s global half: `localPolyZ` (reader A's `ℤ[T]` choice) mapped to OpenAI's
`P x`, the Euler product reindexed along `placeEquivK`, `rank_ℤ A(K)` moved along `modelKB`, and the convergence part
on `Re s > 3/2` (background, as for reader B). The row stays **NOT DONE** (`COVERAGE 0/6` expected: no reading claim
newly closed).

## Environment

Repository reachable (session clone at origin/main; `add_repo` is not a tool of this session). Lean: elan by
`start_run.sh`; pin environment `/home/claude/ext/pin` (`pin_env.sh`, about 8 minutes); openai/math at 25d68c071 by
sparse checkout (toolchain and manifest only); O-ffbsd-b build fetched from 51669449773 (3,651 oleans). 8 GB container;
one compile at a time. CI working.

## CI read by run and job ID

1. Coverage-only 51669449773 (run 2027Z, at 642aff1c), job 159718191833 `coverage (O-ffbsd-b)`: every module built,
   every axiom list standard (0 non-standard); `COVERAGE 0/6` with reader A's Ш `UNIVERSE-SPECIALIZED
   FFBSDShaA.reading_ffbsd_sha_A` and reader B's `UNIVERSE-SPECIALIZED FFBSDShaB.reading_ffbsd_sha_B`, as expected (the
   job's red status is the coverage count, as in every run since 1627Z).
2. Judge 51639518238 (6f4caaf0): every job green, `work` included (job 159618699605). Judge 51657613412 (a5377067):
   `work` cancelled (superseded), every other job green. Judge 51670287438 (33016869, run 2027Z's final commit): `work`
   still running at 23:35Z, every other job green.
3. Coverage-only 51686072885 dispatched at bf00e974 (the first eight modules of this run); superseded by the final
   dispatch below if the workflow's concurrency cancels it.

## Work

1. **Route** (`RANK_A_ROUTE.md`), sized from the build's declarations (`ilean_decls.py`): OpenAI's `TateModule` has the
   `ℤ_ℓ`-action needed, `Tate.V = ℚ_ℓ ⊗ Tate.T` (so `Hom_{ℤ_ℓ}(T, ℚ_ℓ) = Dual V` is Mathlib's
   `LinearMap.liftBaseChangeEquiv`), and run 1027Z's `changeEquiv`/`tate_intertwine` move `V` between separably closed
   fields; the plan needed no new scheme theory.
2. (a1) `RankSplitA.lean`; (a2) `TateQZ.lean` (generation of `ℚ_ℓ/ℤ_ℓ` by the `ℓ^{-n}`; reader A's `ℤ_ℓ`-action is
   precomposition by `rfl`); (a6) `ResidueA.lean`, `ResidueModelA.lean` (`complK` preserves the unit ball by density,
   the ball being clopen; `#k(v) = q_x` through `IsDiscreteValuationRing.equivValuationSubring`); (a3)-(a4) `H1A.lean`;
   (a5) `GalA.lean`, `RestrictA.lean`, `InvA.lean`; (a7, local) `LocalPolyA.lean`. Every file compiled in 20-90 s.
3. **Kernel and elaborator costs met** (both resolved with the existing PROMPT remedies, then one new one):
   `ptsG_gal` (reader A's Galois action through `globalEquiv` and `ptEquiv`) was killed for memory in the kernel
   (bisected per declaration with `debug.skipKernelTC`); stated over a VARIABLE `AB`
   (`FFBSDGalA.ptEquiv_symm_galAct`) and instantiated by `exact`, it passed (remedy (1) of the 2027Z note, positive).
   `h1Loc_gal` hit `whnf` timeouts (seven sorry-bisection compiles): a `rw [map_inv]` in a goal containing a variable
   whose type is `T.V` (reader B's `TateData` field, defeq but not syntactically OpenAI's `Tate.V`) is expensive; the
   same rewrite in a hypothesis that does not mention `T` (`rw [map_inv] at hrel`) is free, and the final `rfl` then
   passes. PROMPT working note added.

## Annex LIV

Pattern: run 2027Z's experiment (a) asked whether its kernel recipe keeps the next closures free of exit 137. This run:
one exit 137 (`ptsG_gal`), removed at once by remedy (1); the rest of the time lost was an elaborator `whnf` cost of a
new kind (rewriting under a `TateData` field type). Root cause and remedy written as a PROMPT working note (newest
first; the oldest note moved verbatim to `PROMPT_NOTES.md`). General tools registered in `validation/TOOLS_EXTRA.txt`
(no replayed bytes changed); `validation/TOOLS.md` regenerated. Experiment for later runs: does stating Galois
compatibilities over a variable abelian variety and rewriting only in `T`-free hypotheses keep the (a7) assembly free
of kernel and `whnf` failures?

## Next step

See `STATE.md`, "Exact next step".
