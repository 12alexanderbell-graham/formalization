# Run 2026-12-25T0627Z

Scheduled. Lock holder from 06:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): reader B's half of the universe route, and with it
reader B's Ш claim closed at every universe; the new tools (smoothness reflected along the universe lift, a DVR's
valuation moved along compatible isomorphisms, a reader-B curve lowered with its places, stalks, function field and
completions) are general.

**What a scientist can now trust without checking, that they could not before:** that blind reader B's Ш claim for
OpenAI's FunctionFieldBSD (for every smooth proper geometrically integral curve `C` over a finite field, in ANY universe,
every abelian variety `A` over `K = k(C)` and every family of local embeddings `σ`, `Ш(A/K)` is finite) follows from
OpenAI's frozen `TheoremA`: **`FFBSDShaBUniv.reading_ffbsd_sha_B_univ`**, the statement of
`ReaderFFBSDB.reading_ffbsd_sha` at every universe, axioms `[propext, Classical.choice, Quot.sound]`, compiled at OpenAI's
pin against the O-ffbsd-b build (`O/ffbsd/universe/axioms_univ.txt`). Until this run it was proved at `Type` only (CI:
`UNIVERSE-SPECIALIZED`). With run 0427Z's reader A result, both blind readings of the Ш claim are now closed at their
stated universe.

**Weakest unchecked step behind it:** the CI's independent compile and statement-level coverage count (coverage-only run
dispatched at this run's final commit; expected `COVERAGE 2/6`); the local compile at the pin and the local coverage
check (work item 8: `COVERAGE 2/6`) are the only checks so far. The row stays **NOT DONE**: both rank claims (background facts and universe)
and both leading claims remain.

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session; `git fetch` and `git checkout -B main
origin/main` moved the stale local `main`, then `start_run.sh`). Lean: elan by `start_run.sh`; pin environment
`/home/claude/ext/pin` by `pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib `v4.34.1` = d13f23b7), O-ffbsd-b
build fetched from CI artifact of run 51728535035 (`fetch_build.sh`, 3,678 oleans; it predates run 0427Z's last five
modules, so `FFUnivSpecNat`, `GalLower`, `PlaceLower`, `ComplLower`, `ShaLower`, `FFBSDShaAUniv` were compiled locally
from their committed sources first). 8 GB container, one compile at a time. CI working.

## CI read by run and job ID

1. Coverage-only 51730816685 (f4708ae9), job 159919382147, and 51731458167 (712663a7), job 159921460370: every module
   0 non-standard; `COVERAGE 0/6` (subsets of run 0427Z's modules, before `FFBSDShaAUniv`), as expected.
2. Coverage-only 51728535035 (26aab8d5), job 159912113194: `COVERAGE 0/6`, reader A's and B's Ш `UNIVERSE-SPECIALIZED`;
   as expected.
3. Coverage-only 51735606470 (34c1f509, run 0427Z's final, expected `COVERAGE 1/6`) and 51732702479: still running at
   09:05Z (started 05:57Z and 05:34Z). Judge 51735967812 (189f0eb9): running. Not read: next run.
4. Dispatched this run: coverage-only **51747153065** at e322a2a0 (all seven modules, the repaired checker; expect
   `COVERAGE 2/6`).

## Work (`O/ffbsd/universe/`)

1. **`SmoothULift.lean`** (general tool, Mathlib only): `locally_ssrd_of_equiv` (`Locally
   (IsStandardSmoothOfRelativeDimension n)` along ring isomorphisms across universes: `IsLocalization.ringEquivOfRingEquiv`
   and Mathlib's cross-universe `IsStandardSmoothOfRelativeDimension.comp`/`.equiv`), **`smoothOfRelativeDimension_of_lift`**.
2. **`CurveLower.lean`**: `kLow`, `ekLow`, `exists_lowerC`, `lowC`, `lowStr`, `lowEC`, `lowC_isIntegral`, `ptC`,
   `ptHomeo`, `isClosed_ptC`, **`stalkEquiv`**, **`lowerCurve D : ReaderFFBSDB.CurveData.{v}`** (all six fields).
3. **`CurveFFLower.lean`**: `stalkIsoL_specializes` (general tool), `stalkEquiv_specializes`, `ptC_generic_inseparable`,
   **`ffEquiv`**, **`ffEquiv_algebraMap`**.
4. **`CurveComplLower.lean`**: `hos_eq_maximalIdeal`, **`valuation_transport`** (general tool), **`hv_transport`**,
   **`placeEquivB`**, `hv_val`, `withValB`, **`kvB`**, **`kvB_alg`**.
5. **`ShaLowerB.lean`**: `toA`, `toB` (reader B's abelian varieties are reader A's: Mathlib's
   `GeometricallyIntegral.isIntegral_of_subsingleton`), **`lowerAVB`**, `mksB`, `galAct_mksB`, `lxB`, `lxB_alg`, `locB`,
   `gxB`, `galAct_locB` (run 0427Z's reader-A tools reused through `toA`).
6. **`ShaBLower.lean`**: `sigmaLow`, `ptMap_locB`, `mksB_galAct`, `cocB`, `isCocycle_cocB`, `sigmaLow_over`,
   `locTriv_cocB`, **`shaLowerB`**, **`shaLowerB_injective`**, **`finite_sha_of_lowerB`**.
7. **`ShaBUniv.lean`**: **`FFBSDShaBUniv.reading_ffbsd_sha_B_univ`** (`finite_sha_of_lowerB` with
   `FFBSDShaB.reading_ffbsd_sha_B` at `lowerCurve D`).

58 declarations, standard axioms (`axioms.txt`, 59 lines with the assembly), no `sorry`. Manifest line O-ffbsd-b
extended with the seven modules (`check_manifest.py` OK).

8. **Coverage checker repaired** (`scripts/external/coverage_check.lean`, annex LIV, strengthening the tool's robustness, not
   its standard): the local statement-level count (`#closure_coverage` on Readings.FFBSDA/B and the closures) first
   ABORTED with a `whnf` heartbeat timeout while comparing reader B's Ш claim with some closure theorem: `try … catch`
   in `defEqCapped` does not catch a runtime exception, so one pathological comparison stopped the whole command and
   no later claim was counted (in CI this would have shown as an error, not as a count). Now each comparison runs
   under `tryCatchRuntimeEx` with its own heartbeat budget (`Core.withCurrHeartbeats`), and a timeout counts as NO
   match (it can only lower a count). Control `coverage_control/run.sh`: OK (19 lines as expected). With the repaired
   checker the local count is **`COVERAGE 2/6`**: `ReaderFFBSDA.reading_ffbsd_sha` closed by
   `FFBSDShaAUniv.reading_ffbsd_sha_A_univ`, `ReaderFFBSDB.reading_ffbsd_sha` closed by
   `FFBSDShaBUniv.reading_ffbsd_sha_B_univ`; the rank and leading claims NOT CLOSED.

## Measure

FunctionFieldBSD reading claims proved at their stated universe from OpenAI's frozen theorem: 1/6 → 2/6 by the local
compile (readers A's and B's Ш; CI counts pending). Universe route: reader A (v1)-(v4) → readers A and B.

## Annex LIV

- Experiment (a) of STATE step 8 (run 0427Z's note, one spelling per object): positive, and the same failure appeared in
  a new form, recorded as this run's working note: an instance search that fails on a CONCRETE curve
  (`lowerCurve D`) although it succeeds on a variable one, because elaboration unfolds `(lowerCurve D).C` to `lowC D`
  and instances keyed to the other spelling no longer unify (`IsDomain`, `IsFractionRing` of a stalk); stating the
  lemma over variable curves (`hv_transport`) fixed it at once. Also: `rw [e]` then `exact h` across `ULift` instance
  paths timed out where passing the equation as an argument (`(f) (hf : f = …) … rfl`) passed.
- Experiment (c) (run 0027Z's note, closure over a variable curve): positive (the fix above).
- Experiment (e) (sizing from the library): positive: the route was sized from the library (Mathlib's
  `HasRingHomProperty` for `SmoothOfRelativeDimension`, cross-universe `IsStandardSmoothOfRelativeDimension.comp`,
  `RingEquivClass.isDiscreteValuationRing`, `stalkSpecializes_stalkMap`, `mem_integers_of_valuation_le_one`, run 1627Z's
  `val_eq_of_le`) and the whole of reader B's half took about 110 minutes.
