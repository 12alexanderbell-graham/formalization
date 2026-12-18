# Run 2026-12-18T1227Z (scheduled; lock holder from 12:28Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** OpenAI's Euclidean Ramsey paper (O21) says that a spherical set whose point evaluations are independent on quadratic polynomials is Ramsey. OpenAI's Lean states this only for sets of full affine span, with independence over a coordinate field of a product-vector family. The claim as the manuscript states it (any ambient dimension, real independence of evaluations), read blind by three readers, is now machine-checked from OpenAI's theorem on two kernels. O21's manuscript claims read so far are all checked: 15/15 reading claims.

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged. For this run's work: nothing rests on one kernel (O-ramsey-quad leanchecker 4/4).

Environment: repository reachable (no `add_repo` tool in this session; the clone was in place on a detached HEAD at origin/main, the stale local `main` reset to origin/main, nothing on the remote rewritten); local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/ext/pin`; CI working. openai/math through our CI build artifacts only (`gh api` 403, not retried). Noted: `start_run.sh`'s `release_watch.py` makes a blobless `git clone` of openai/math, so the git channel answers; it was not used to read any file (open question to Alexander, `STATE.md`).

## What we did

1. **O21, quadratic-independence sufficient condition (lines 109-111), closed for readers A, B, C** from the frozen `spherical_quadraticIndependent_ramsey_all` (plan of run 1027Z, `runs/2026-12-18T1027Z/O/ramseyquad/PLAN.md`). `runs/2026-12-18T1227Z/O/ramseyquad/Alg.lean` (general tool `vanish_quad`: monomials of degree ≤ 2 classified as `sng α + sng β`; a relation among products of fixed affine combinations of `z i` with `z i none = 1` kills every degree ≤ 2 polynomial) and `Closure.lean` (the set carried into ℝ^k by an orthonormal basis of the span of `a i - x0`: full affine span, distances kept, centre = projection of the old centre by Pythagoras; a relation over the coordinate field is a real relation; frozen `Ramsey b` pulled back). Compiled at the pin, standard axioms, about 30 minutes. **Replay O-ramsey-quad 50297893503 PASSED** (match, standard axioms on the closures and on OpenAI's theorem, nanoda 8,573,294 export lines, COVERAGE 3/3), **leanchecker 4/4**. O21: 15/15 on two kernels; NOT DONE only on the unread claims behind `EuclideanRamseyNine` and `GrahamSpherical`.
2. **O104 (Lech / Dutta corollary): first closure work.** The row said "Replay not yet dispatched" (stale: PASSED 2026-12-02) and "Closures not attempted". Re-replayed for a build (50298200196, replay PASSED; leanchecker running at 13:41Z), frozen `dutta_domain` read (`lib_probe.sh -p`; it asserts the Dutta limit exists). Hilbert–Samuel bridge for readers A, B, C (`runs/2026-12-18T1227Z/O/lech/HS.lean`, standard axioms at the pin, first compile) and bridge 2, a matrix complex as OpenAI's `CochainComplex (ModuleCat R) ℤ` (`Cx.lean`: `ChainComplex.of` extended along `embeddingDownNat`; bounded, free, finite terms; compiled at the pin). Remaining bridges planned with sizes in `runs/2026-12-18T1227Z/O/lech/PLAN.md`; readings concatenated as `Readings.Lech`.

## Annex LIV

- **Cause.** STATE.md's `## Exact next step` section held step 4t of run 2026-12-09T2228Z for nine days; every run since wrote its real next step into the "Last updated" paragraph and never touched the section. A run that read the section was sent to work done long ago.
- **Fix.** The section now holds the current next step, names the run that wrote it first, and is rewritten every run; the 4t text moved verbatim to `STATE_HISTORY.md`. `start_run.sh` prints the section and warns when the run it names is not the "Last updated" run (control: the previous STATE.md gives `lu=1027Z ns=2026-12-09T2228Z`, a warning; the new one none).
- **Experiment.** Next runs: does the warning stay silent (sections kept current), and does a run start from the section?

## CI

- O-ramsey-quad 50297893503: replay PASSED (PIN CHECK PASSED; `spherical_quadraticIndependent_ramsey_all` standard axioms by direct walk, 62,509 constants; closures 19 axiom lists, 0 non-standard; nanoda OK 8,573,294 lines; COVERAGE 3/3), leanchecker 4/4 PASSED.
- O-lech 50298200196: replay PASSED, leanchecker 4/4 PASSED (build artifact for the closure, two days).
- Observation for a later run: the commit-msg hook's `--skip` path took 110 s on a one-line message (`check_commit_msg.py`), so a commit plus push in one tool call can hit the two-minute tool limit (it did twice this run; nothing lost). Not diagnosed.
- O-erdosap (50279532017) still building at 13:41Z (started 10:49Z).

## Measure

Reading claims closed on CI this run: 3 (O21 quadratic A, B, C). O21 15/15 on two kernels. O104: 2 of 5 closure bridges (Hilbert–Samuel for all three readers; the complex construction, reader-independent). One general tool (`vanish_quad`, with `classify`).

## Next

`STATE.md`, section Exact next step.
