# Run 2026-12-25T0027Z

Scheduled. Lock holder from 00:31Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the last piece of reader A's rank route, so that
reader A's blind rank claim is derived from OpenAI's frozen `TheoremA`, modulo background facts only.

**What a scientist can now trust without checking, that they could not before:** that blind reader A's rank part of
function-field BSD (`ord_{s=1} L(A,s) = rank_ℤ A(K)`, with `L` built from the global Tate module, global Galois
group and integer local factors) follows from OpenAI's frozen theorem, for every global function field `K : Type`,
abelian variety, prime `ℓ ≠ p` and family of local choices, given two facts the brief states as known: the local
factors have integer coefficients, and the Euler product equals a rational function of `q^{-s}` on `Re s > 3/2`:
**`FFBSDRankA.reading_ffbsd_rank_A_of_conv`**. On the way: reader A's L-function IS OpenAI's Euler product at every
`s` (`FFBSDRankA.lfun_eq_euler`, over any reader-B curve), reader A's `rank_ℤ A(K)` is OpenAI's `BSD.rank`
(`rank_eq`), and reader A's integrality hypothesis is exactly the integrality of OpenAI's own `P_x(q_x X)`
(`hint_iff`), so it does not depend on reader A's definitions being right. Readers A and B now agree on the rank part
modulo background. 11 declarations, axioms `[propext, Classical.choice, Quot.sound]` (`O/ffbsd/rankA/axioms.txt`),
compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the O-ffbsd-b build of
51669449773 with run 2227Z's nine modules compiled first.

**Weakest unchecked step behind it:** the two background facts, now both judged by referees (convergence: run
0627Z; integrality: this run, `O/ffbsd/referee/REFEREE.md`, Sonnet, material only: BACKGROUND, true at every place
by the Néron model and Weil's integrality (cited from memory), reader A's `localPolyZ` FAITHFUL), neither proved; and the universe:
the closure is at `Type`, reader A states every universe. The row stays **NOT DONE** (`COVERAGE 0/6` expected).

## Environment

Repository reachable (session clone at origin/main; `add_repo` is not a tool of this session). Lean: elan by
`start_run.sh`; pin environment `/home/claude/ext/pin` (`pin_env.sh`, about 8 minutes); openai/math at 25d68c071 by
sparse checkout (toolchain, manifest, `OAI/AlgebraicGeometry/FunctionFieldBSD` sources); O-ffbsd-b build fetched from
51669449773 (3,651 oleans). 8 GB container; one compile at a time. CI working.

## CI read by run and job ID

1. Coverage-only 51687262486 (run 2227Z's final commit eecc4ded), job 159776988187 `coverage (O-ffbsd-b)`: every module
   built, every axiom list standard (the nine `rankA` modules: 0 non-standard); `COVERAGE 0/6`, readers A's and B's Ш
   `UNIVERSE-SPECIALIZED`, as expected (the job's red status is the coverage count). 51686072885 (bf00e974, first
   eight modules): completed, superseded by 51687262486.
2. Judge 51670287438 (33016869): every job green, `work` included. Judge 51687259331 (eecc4ded): running at 00:55Z.
3. Coverage-only 51698087939 dispatched at a7bf3cc0 with `Closure.FFBSDRankA`; 51701956494 at 9dc94413 with it and the three `FFUniv` modules (final).

## Work

1. **(a7) global half** (`O/ffbsd/rankA/RankA.lean`, route `runs/2026-12-24T2227Z/O/ffbsd/rankA/RANK_A_ROUTE.md`):
   `localPolyZ_map` (reader A's choice of an integer polynomial maps to the rational one, by injectivity of
   `ℚ → ℚ_ℓ`), `int_iff`, `localPolyQl_rat` (reader A's `localPolyQl = P(q_x X) ⊗ ℚ_ℓ`, from 2227Z's `localPolyQl_eq`
   and run 1027Z's `reader_localPoly`), `hint_iff`, `factor_eq`, `lfun_eq_euler` (`tprod` reindexed along
   `(places D).trans w`), `rank_eq` (`pushEquiv` at `e⁻¹`, `ptsEquiv`, `ratEquiv`), `cast_ne_zero`,
   `rank_order_of_curve` (over ANY reader-B curve), `rank_order_A` (the model curve of run 1427Z:
   `placeEquivK`, `complK`, `complK_toKv`, `complK_le_one_iff`, `card_eq`), `reading_ffbsd_rank_A_of_conv`. First
   compile: five errors (an instance not found for `avB … .X` inside the concrete proof, `IsLocalPoly` without the
   local algebra instance, `map_natCast` rewriting the wrong cast, section variables not included); with the proof
   restated over a variable curve the second compile passed (about 2 minutes).
2. **Integrality is not in `TheoremA`.** OpenAI's `IsLocalPoly` gives `P ∈ ℚ[X]`; no public declaration of the build
   states integer coefficients (`FrobeniusPolynomials/API.lean`, `Spec.lean`: `Result` over `ℚ`; sources grepped for
   `ℤ[X]`, `Polynomial ℤ`, `lifts`). Reader A's `localPolyZ` is `1` (junk) where no integer polynomial exists, so the
   closure keeps integrality as a hypothesis. Referee (Sonnet subagent, `O/ffbsd/referee/MATERIAL.md` only):
   BACKGROUND; true at good and bad places (the referee assembles it from the Néron model's identity component and
   Weil's integrality, cited from memory, no single numbered theorem); `localPolyZ` FAITHFUL; "the claim follows up to background". Its third check item (a wrong
   reader definition could make `hint` false and the fact vacuous) is answered by `hint_iff`: the hypothesis is a
   statement about OpenAI's frozen polynomials alone.
3. **Universe route** (`O/ffbsd/UNIVERSE_ROUTE.md`), sized from the library: Mathlib at the pin has `Shrink.ringEquiv`
   and `TopCat`/`CommAlgCat` universe lifts but no universe lift or lowering of `Scheme`, `LocallyRingedSpace` or
   `CommRingCat`; OpenAI's build has none. Pieces (v1)-(v4); (v2) (schemes) is the least certain.
4. **First universe-link pieces, general and Mathlib only** (`O/ffbsd/universe/`; 23 declarations, standard axioms,
   `universe/axioms.txt`): `RingULift.lean` (`CommRingCat.uliftFunctor`, fully faithful, preserving limits of small
   shapes and filtered colimits, by reflection along `forget` with `AsSmall` for the colimits' existence;
   `isSheaf_comp_uliftFunctor`); `SpaceULift.lean` (`FFUniv.opensEquiv` as a dense subsite, `liftPresheaf`,
   **`isSheaf_liftPresheaf`**, **`stalkIso`** through `Functor.Final.colimitIso`, `isLocalRing_stalk`,
   **`liftLRS`**: the universe lift of a locally ringed space); `FieldLower.lean` (**`countable_functionField`**,
   **`lower`**: reader A's function-field package at `Type u` moved to `Type` with compatible ring isomorphisms,
   `Lowered.hconst`). Each compiled at the first or second attempt; the route's status line says what is next.

## Annex LIV

Pattern: the first compile of an assembly over the CONCRETE model curve failed on instance search and elaboration
details that do not arise over a variable curve (as in runs 1827Z and 2027Z for (t3)/(t4)); stating
`rank_order_of_curve` over any reader-B curve and instantiating once removed them. Also: passing reader A's places
as an `Equiv` (`w : D.Place ≃ Place K`) rather than a function made the `tprod` reindexing cast-free. PROMPT working
note added (newest first; the oldest note moved verbatim to `PROMPT_NOTES.md`). Tools registered in
`validation/TOOLS_EXTRA.txt`; `validation/TOOLS.md` regenerated. Experiment for later runs: does stating the whole
assembly over a variable curve make the concrete instantiation a one-line `exact` again?

## Next step

See `STATE.md`, "Exact next step".
