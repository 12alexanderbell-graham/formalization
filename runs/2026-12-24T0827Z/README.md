# Run 2026-12-24T0827Z

Scheduled. Lock holder from 08:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the local-factor link, the weakest unchecked step
named by run 0627Z.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's local factor
(`IsLocalPoly`, a determinant on étale `H¹` of `A` over `bar K Kv` under its pullback Galois action) is EXACTLY the
textbook local factor on `Hom(V_ℓ A, ℚ_ℓ)` with the contragredient action, for every abelian variety over every field
and every place: Lean theorems **`FFBSDEquiv.kappaEquiv_act`** (an isomorphism `Dual V_ℓ ≅ H¹` carrying
`χ ↦ χ ∘ conj σ` to OpenAI's `act σ` for every `σ : Gal Kv`), **`FFBSDEquiv.cart_conj`** (`A.map` along `σ` carries the
point of `conj σ y` to the point of `y`, so `conj σ` is the point action of `σ⁻¹`), **`FFBSDEquiv.isLocalPoly_iff`** and
**`FFBSDLocalRev.isLocalPoly_iff_rev`** (OpenAI's normalized `P` is the reversed characteristic polynomial of the
contragredient geometric Frobenius on the inertia invariants of the dual Tate module, at `X/q`: reader B's `localPoly`
form). With it the general tool **`FFBSDKummerSemi.rational_semi`**: the Kummer map `Dual V_ℓ → H¹` is natural along
any scheme map compatible with multiplication by `n` and translations (OpenAI proves it only for group maps over the same
base). All standard axioms (`O/ffbsd/equiv/axioms.txt`: 19 declarations, `[propext, Classical.choice, Quot.sound]`),
compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the O-ffbsd-b build of run
51531590083; CI coverage-only 51554140501 dispatched at acbcd63c with the three modules on line O-ffbsd-b.

**Weakest unchecked step behind it:** reader B's `TateData` against OpenAI's points: reader B's Tate module lives on
`A(SeparableClosure Kv)` under `Gal(Kv^sep/Kv)` with inertia and Frobenius defined through the residue field of the
integral closure; OpenAI's on `A(bar K Kv)` under `Gal(AlgebraicClosure Kv/Kv)` with roots of unity. Not proved yet, so
no reader's rank or leading claim is closed. The row stays **NOT DONE**.

## Environment (XLIX)

Repository reachable (the session clone's local `main` was 50 commits stale and divergent; saved as branch
`local-stale-main`, local `main` moved to origin/main, then `start_run.sh` read). `add_repo` is not a tool of this
session; the repository was already cloned with push access. Lean: elan present; pin environment `/home/claude/ext/pin`
(`pin_env.sh`, Mathlib cache); O-ffbsd-b build fetched (`fetch_build.sh`, artifact 17747378268 of 51531590083, 3,610
oleans); openai/math at 25d68c071 by sparse checkout (`FunctionFieldBSD/`, `MixedTate/AV/`, `Deep/Et/`, `Deep/ATower/`,
`Geo/`, `AbelianVarieties/`). CI working.

## CI read by run and job ID

1. Coverage-only 51531590083 (run 0627Z, O-ffbsd-b at fdcbf684), job 159259257188: `COVERAGE 0/3 reading claims closed`,
   `NOT CLOSED ReaderFFBSDB.reading_ffbsd_sha [UNIVERSE-SPECIALIZED FFBSDShaB.reading_ffbsd_sha_B …]`, every axioms list
   0 non-standard. As expected (an incomplete line exits 1). Its artifact is this run's build.
2. Judge 51527277507 of c7419b0f (run 0627Z's prose fix): **`checked (strict)` green** (job 159245152782), nanoda and
   leanchecker shards green; **`work (drafts, sorry allowed)` FAILED** (job 159245153422, 06:56Z-09:02Z, step
   `lean-action`, then the closed-audits step). No `Work/` file changed between the green b488d2e7 (work job
   159157982165 green) and c7419b0f (prose only); the job log was not retrievable (`BlobNotFound`), so the cause is not
   known. The judge 51532515193 of 6752741f was still running at the end of this run: its work job decides whether
   this is a defect or the runner.
3. Coverage-only 51549584822 (aef92d4a) and 51552059028 (e816613f) of this run: cancelled for 51554140501, which carries
   every module of this run.

## Work

1. **Why run 0627Z's route could not work as written** (annex LIV): OpenAI's `Kummer.integral_pull` is proved with
   `char`, `char_eval`, `raw`, `equiv`, all PRIVATE to `FrobeniusPolynomials/Kummer.lean` (Lean module system), and the
   value of `Kummer.integral` is not exposed; so nothing beyond `rational_inj` and `rational_pull` (group maps over the
   same base) can be proved about OpenAI's map from outside. `ilean_decls.py` listed those names as `_private.…` but did
   not say so; it now prints `PRIVATE <name>` (and `--public`, `--selftest`), and the PROMPT note says to check a
   proof's names before routing through it.
2. **General tool** (`O/ffbsd/equiv/KummerSemi.lean`): the Kummer map rebuilt from OpenAI's public pieces;
   **`rational_semi`**, `integral_semi` (natural along any scheme map with `[n]` and translation compatibility),
   `rational_inj`, `integral_inj`. First compile after four small fixes (argument order of `Deck.cl_pull`).
3. **Equivariance** (`Equiv.lean`): `tw_alg` (OpenAI's twist is `LocalPoly.semi`, by `pullback.hom_ext`),
   `comm_natCast`, `hp`, `liftRat_conj`, `hf`, `kappa_semi`, `kap_bijective`, **`kappaEquiv_act`**, **`cart_conj`**,
   `map_dualInv`, **`isLocalPoly_iff`**. A `whnf` timeout at `kappa_semi` was the elaborator inferring the group scheme
   from `LocalPoly.semi`'s type; giving the `Good` arguments explicitly fixed it (PROMPT note).
4. **Normalization** (`LocalRev.lean`): `eval_reverse_charpoly` and `eval_det_iff` (general, Mathlib only),
   **`isLocalPoly_iff_rev`**. A `whnf` timeout when rewriting inside the OpenAI-typed goal went away with the step
   stated once over an abstract space (as run 1827Z's note says).
5. Manifest line O-ffbsd-b extended with `Closure.FFBSDKummerSemi`, `FFBSDEquiv`, `FFBSDLocalRev` (`check_manifest.py`
   OK); coverage-only 51554140501. Route: `O/ffbsd/ROUTE.md`.

## Annex LIV

- Experiments evaluated: (a) run 0627Z's brief note: no brief written this run (not evaluated); (b) run 0627Z's
  `check_bare_cites.py` binder rule: the judge of c7419b0f passed the records step (positive); (c) run 0427Z's
  local-objects-as-parameters note: `Equiv.lean` uses abbrevs and theorem parameters, no `let` instances; the two
  timeouts this run had other causes (inference of an implicit group scheme; a rewrite in an OpenAI-typed goal), both
  fixed by the older notes' remedies (explicit arguments; one lemma over abstract types).
- New: `ilean_decls.py` PRIVATE marking (`--selftest` passes); PROMPT note; oldest note moved to `PROMPT_NOTES.md`.

## Not done

- No reader's rank or leading claim is closed (reader B's `TateData` against OpenAI's points and Galois group, the
  inertia and Frobenius predicates, the Euler product reindexing remain: `O/ffbsd/ROUTE.md`).
- The work-job failure of judge 51527277507 is not diagnosed (log unavailable).
- No message to Alexander: no verified finding against the release and nothing seriously wrong.
