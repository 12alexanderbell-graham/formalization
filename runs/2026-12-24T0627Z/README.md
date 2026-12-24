# Run 2026-12-24T0627Z

Scheduled. Lock holder from 06:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the rank and leading-term claims, the largest open
part of the row.

**What a scientist can now trust without checking, that they could not before:** that OpenAI's frozen `TheoremA`
(FunctionFieldBSD) fixes the order and the leading coefficient at `s = 1` of EVERY meromorphic continuation of its
Euler product, from any half-plane (order = `rank A(K)`, limit = OpenAI's BSD formula), Lean theorem
**`FFBSDLRank.order_and_leading`**; that the one conjunct of readers A and B that `TheoremA` cannot give (a continuation
agreeing with the Euler product on `Re s > 3/2`, i.e. Weil's bound) is exactly separable from the claim
(**`FFBSDRankSplit.rank_iff`**) and was judged background by an independent referee, so it is not a gap of the
release; and that OpenAI's untwisted Kummer map `Hom(V_ℓ A, ℚ_ℓ) → H¹_et` is an isomorphism over `bar K Kv` for every
abelian variety over every field (**`FFBSDKappa.kappa_bijective`**; OpenAI's library proves it only over finite fields).
All standard axioms (`O/ffbsd/analytic/axioms.txt`: 12 declarations, `[propext, Classical.choice, Quot.sound]`),
compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the O-ffbsd-b build of run
51499885691; CI coverage-only 51531590083 dispatched at fdcbf684 with the four modules on line O-ffbsd-b.

**Weakest unchecked step behind it:** the local-factor link. The readers' local factor is the contragredient action on
`Hom(V_ℓ A, ℚ_ℓ)^{I_v}`; OpenAI's is `LocalPoly.act` on étale `H¹` of `A` over `bar K Kv`. The Kummer map between them is
now bijective, but its Galois equivariance (for the semilinear `LocalPoly.semi σ`) is not proved, so no reader's rank
or leading claim is closed yet. The row stays **NOT DONE**.

## Environment (XLIX)

Repository reachable (session clone; shallow, so `git pull --ff-only` reported a divergence that is only the shallow
boundary: local `main` moved to origin/main, `start_run.sh` confirmed). Lean: elan present, Lean 4.35.0/4.34.1; pin
environment `/home/claude/ext/pin` (`pin_env.sh`, Mathlib cache, 10 minutes); O-ffbsd-b build fetched
(`fetch_build.sh`, artifact 17743360882, 3,599 oleans, 1.0 GB zipped); openai/math sources at 25d68c071 by sparse
checkout (`FrobeniusPolynomials/`, `LFunctions/`, `NeronModels/`, `AbelianVarieties/`, `MixedTate/AV/`). CI working.

## CI read by run and job ID

1. Coverage-only 51518183349 (run 0427Z, O-ffbsd-b at 172cfb83), job 159215723672: `COVERAGE 0/3`, `NOT CLOSED
   ReaderFFBSDB.reading_ffbsd_sha [UNIVERSE-SPECIALIZED FFBSDShaB.reading_ffbsd_sha_B …]`, every axioms list standard
   (0 non-standard). As expected (an incomplete line exits 1).
2. Coverage-only 51499885691 (run 0227Z, fc27d2d3), job 159155978825: `COVERAGE 0/3`, no specialization yet (older
   modules); superseded by 1.
3. **Judges 51500536965 (b488d2e7) and 51518687950 (f4379bf9): `checked (strict)` FAILED** (jobs 159157981460,
   159217258942), on the records step only: `StatementDeps.lean:724: STATE.md/FINDINGS.md cite v.K: no such constant in
   Checked (namespace v exists)` (five times) and `v.loc` (once); every Lean check passed (317 headlines, nanoda and
   leanchecker shards green). Cause: runs 0227Z and 0427Z quoted OpenAI's local objects by their binder-prefixed names in
   backticks; records commits skip CI, so the failure surfaced only at the next Lean commit's judge and two runs ended
   without seeing it. Fixed in c7419b0f (unquoted in `STATE.md` and the verbatim copies in `STATE_HISTORY.md`); judge
   51527277507 of that commit was running at the end of this run (`checked (strict)` in progress at 07:01Z).

## Work

1. **Root cause of the red judge** (annex LIV): `scripts/trust/check_bare_cites.py`, the commit-hook mirror of the
   records rule, only saw bare words; it now also flags dotted tokens with a one-letter binder (`--selftest` has the
   control). PROMPT working note.
2. **Analytic link** (`O/ffbsd/analytic/Half.lean`, general tool, Mathlib only): `FFBSDHalf.eventuallyEq_of_eqOn_open`
   (identity theorem on ℂ for meromorphic functions agreeing on an open set), `order_eq_of_leading` (a nonzero leading
   limit fixes `meromorphicOrderAt`), **`transfer`**, `meromorphicOn_ratExp`. `LRank.lean`: `FFBSDLRank.euler`,
   `lValue_meromorphic`, `lValue_eq_euler` (OpenAI's `HasProd` gives the `tprod`), **`order_and_leading`**,
   `exists_continuation`. Compiled at the first or second attempt.
3. **The half-plane conjunct** (`RankSplit.lean`): **`FFBSDRankSplit.rank_iff`**, over reader B's own definitions at
   every universe. Referee (Opus, alone, material assembled verbatim in `O/ffbsd/referee/MATERIAL.md`, report
   `REFEREE.md`): the half-plane is background; readers A and B's existential rank claims are stronger than the claim, a
   Translation defect caused by the brief (the brief stated "the product converges for Re s > 3/2" inside the
   definition); reader C's universal rank claim and reader B's leading claim are faithful on this point; OpenAI's
   frozen statement says the same as the textbook here (no finding against the release). General fix: PROMPT note (a
   brief separates background theorems from the claim). Blocker line in `validation/EXTERNAL_BLOCKERS.md`.
4. **Kummer comparison** (`Kappa.lean`): search with `ilean_decls.py` found OpenAI's `FFPoly.Kummer.rational`
   (`FrobeniusPolynomials/Kummer.lean`, injective; bijective only over closures of finite fields via `FFPoly.compare`)
   and `LocalPoly.kummer` (`NeronModels/LocalFactors/Kummer.lean`: `V_ℓ A ≅ H¹` with a Tate twist through `Pic` and a
   polarization, equivariant for geometric Frobenius and inertia). **`FFBSDKappa.kappa_bijective`**: injectivity plus
   `finrank` through `kummer`, `changeClosure`, `onPoints`; `geom_eq` (`rfl`).
5. Searched and NOT found in OpenAI's library: a Riemann-hypothesis or root-size bound for the Frobenius polynomials
   (`FFPoly.Result` has degree, value at 0, Tate characteristic polynomial; `BSD.Continuation` has an unnamed `c`).
6. Route for the next piece (`O/ffbsd/ROUTE.md`): Galois equivariance of κ through `FFPoly.Deck.cl_pull` (stated for
   ANY scheme maps), `AGp.Cart.comm_addHom`, `Cart.twist`, lifted as in `Kummer.integral_pull`.
7. Manifest line O-ffbsd-b extended with `Closure.FFBSDHalf`, `FFBSDLRank`, `FFBSDKappa`, `FFBSDRankSplit`
   (`check_manifest.py` OK); coverage-only 51531590083.

## Annex LIV

- Experiment evaluated: run 0427Z's note (local objects as theorem parameters): `FFBSDKappa` takes `Kv` and the base
  change as parameters/abbrevs, no `let`-bound local instances; no `whnf` timeout; compiled in four short loops
  (positive, one more data point).
- New: `check_bare_cites.py` binder rule; PROMPT note (briefs: background theorems apart from the claim; quoting rule;
  three Lean traps); oldest note moved to `PROMPT_NOTES.md`.

## Not done

- No reader's rank or leading-term claim is closed (equivariance of κ, Galois groups and Tate-module transfer, Euler
  product reindexing remain; readers A and B's rank claims also need Weil's bound, judged outside the claim).
- No message to Alexander: no verified finding against the release (the half-plane point is a defect of our own
  brief) and nothing seriously wrong (the red judge was a prose rule and is fixed at the source).
