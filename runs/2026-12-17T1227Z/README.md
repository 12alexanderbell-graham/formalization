Now: O94 (Heilbronn) and O50 (Gaussian propeller) have every reading claim settled except disclosed gaps; a defect of our own leanchecker retry (a killed `timeout` left its leanchecker running, and the watchdog then killed the next module as "parallel") is fixed, and failed shards can now be re-run with current scripts on an earlier run's build.

# Run 2026-12-17T1227Z (scheduled)

Role: lock holder from 12:35Z (no lock held at start; 1027Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head on a stale shallow `main`, reset to origin/main, every local commit on origin);
elan, Lean 4.35.0, plus OpenAI's pin (Lean 4.34.1, Mathlib d13f23b) built with `pin_env.sh` in the scratchpad;
2 cores, 7 GB, no swap. CI read through `gh api`. Auto mode refused one step: installing a workflow linter
(`actionlint-py` from pip) to lint `external.yml`; not worked around (the YAML was checked by parsing it, the edited
jobs by running them on CI).

**THE RESULT:** part 3 (the gates that judge outside work): two more OpenAI families have every claim of their blind
readings settled in Lean except the gaps OpenAI's own scope documents disclose, and the replay tool that checks the
largest outside proofs lost modules to a defect of its own, now fixed with a test that reproduces the CI condition.

**What can a scientist now trust without checking it themselves, that they could not before?** That reader A's and B's
"the maximum defining Δ(n) exists" and reader B's refutation of the almost-n⁻² bound follow from OpenAI's frozen
Heilbronn statements (O94, CI 50057689827: COVERAGE 8/14, was 4/14; the 6 open are the disclosed Theorem 1.1 for every
n), and that the Gaussian propeller's sharpness (equality at the three 120° sectors) as readers A and B wrote it follows
from OpenAI's frozen `all_partitions` (O50); reader C's sharpness reading is false as written, proved in Lean.

**Weakest unchecked step:** the 7 kernel-skipped transcendence modules (252 declarations) still rest on nanoda alone,
and the leanchecker shards of the five kernel-heavy lines are still running or failed (see item 3).

## What we did
1. **O94, Heilbronn (`runs/2026-12-17T1227Z/O/heilbronn/Max.lean`, module `Closure.HeilbronnMax`, line O-heilbronn).**
   For n ≥ 3 the smallest triangle of an indexed family, `g f = min` over distinct index triples, is continuous on
   `([0,1]²)ⁿ` (compact), so it has a maximiser; for injective families `g` is Δ of the image, every n-point set is
   such an image, and a non-injective maximiser forces every Δ(P) = 0. Closed: `max_exists_A` (reader A's
   `reading_Delta_max_exists`), `delta_exists_B`, `almost_false_B` (reader B's refutation of the almost-n⁻²
   formulation, from the frozen `almost_n_minus_two_refuted`), `almost_fails_at_half_B`. CI 50057689827: replay
   PASSED (match, standard axioms, `Closure.HeilbronnMax` 23 declarations 0 non-standard, nanoda), COVERAGE 8/14;
   leanchecker 4/4 PASSED.
2. **O50, Gaussian propeller.** (a) `RefuteC.lean` (`Closure.PropellerRefuteC`): reader C's sector rotation
   `exp (-(2πj/3) : ℝ)` is a positive real, not `exp(iθ)`, so its three cells are one sector of positive Gaussian
   measure; `refute_C_sharp : ¬ reading_propeller_sharp` (standard axioms). Class REFUTED-LEAN, a reader translation
   error. (b) `Sharp.lean` (`Closure.PropellerSharp`): the readers' `arg` sectors and the frozen `√3` sectors differ
   only on three lines `x₁ = 0, ±√3 x₀` (kernels of nonzero functionals: Lebesgue-null, so Gaussian-null); off them,
   reader A's cell i is the frozen cell i and reader B's cell i the frozen cell τ i, τ = (0 2 1); set integrals over
   a.e.-equal sets agree and the functional is a sum over cells. `sharp_A`, `sharp_B` closed from `all_partitions`
   (standard axioms, compiled at the pin). CI O-propeller 50063939214 replay PASSED (match, standard axioms, nanoda;
   `Closure.PropellerSharp` 32, `Closure.PropellerRefuteC` 5 declarations, 0 non-standard), COVERAGE 5/6, the sixth
   (reader C's sharpness) refuted; leanchecker 4/4 PASSED at 14:10Z: **O50 DONE (statement level)**.
3. **Leanchecker retry defect (annex LIV).** O-fourexp shards 3, 6, 8, 14 and O-schanuel shards 1, 2, 5, 7 of the
   one-kernel runs (50013734008, 50013710990) lost modules in the one-at-a-time retry: the first module died with 137
   and no watchdog line, then the watchdog counted two leanchecker processes during a retry that runs one module and
   killed the live one as "parallel" (DOrdinary at 6.3 GB, MixedAssembly, DSequence, …). Cause: a 137 that ends
   `timeout` or `lake` leaves the leanchecker below it running (or, on the hosted runner, a zombie), and both the
   next retry and the watchdog's process count saw it. Fixed in `replay.sh`: `lc_run` kills and waits for the rest of
   its process group after any failure, prints the cgroup's `memory.events` (oom_kill count) on a failure, and the
   watchdog counts live processes only; the workflow's second attempt waits until memory is released.
   `scripts/external/lc_run_test.sh` (fake `lake` and `leanchecker`) runs before every second attempt; control: the
   old `lc_run` fails it, and under a non-reaping subreaper (what we take the runner to be; not verified) the old test fails and the new one
   passes. The first CI run of the test (50055274663) failed with the same symptom (one leanchecker left in cases 2-4),
   which is how the zombie case was found.
   Not every failure is ours: O-schanuel shards 4, 6, 8 timed out on single modules alone at 13 GB resident + 11 GB
   swap for 90 minutes (`LgPrincipal`, `FiniteProof`, `PPeriodFormula`): leanchecker on those needs more than the
   runner.
4. **Re-running chosen shards with current scripts.** `rerun-failed-jobs` re-runs the original commit's scripts,
   defect included. New `external.yml` inputs `lc_from_run` and `lc_only_shards` run chosen leanchecker shards of chosen
   lines on the build artifact an earlier run's replay job left (two-day retention), with no replay job; the run is
   named "leanchecker shards of run <id>", and `replay_status.py` credits its shard results to that run, a later
   such run overriding an earlier one. First use: 50064969282 (O-fourexp shards 3, 6, 8, 14 of 50013734008).
5. **DONE audit** (`done_audit.py`, every row): DONE-OPEN O44, O52 (both explained in their rows: O44's two open
   claims are not readings of the source, O52's are refuted in Lean in a file the tool does not match), DONE-NOTPASSED
   O155, NOTDONE-BUT-CI O53 O55 O57 O68 O81 O119 (adjudicated earlier as resting on disclosed index items). No new
   false DONE.

## Measure
COVERAGE on CI: O-heilbronn 4/14 → 8/14 (the other 6 are the disclosed Theorem 1.1). O-propeller 3/6 → 5/6 on CI, the sixth
refuted in Lean. Reading claims of the queue settled this run: 7.

## Next
1. O-heilbronn and O-propeller leanchecker 4/4 PASSED (read 14:10Z); O50 DONE (statement level). Read the Lean judge
   50066159195 of a363d61 if this run did not finish reading it.
2. Read 50064969282 (O-fourexp shards 3, 6, 8, 14 with the fixed `lc_run`): for each failed module, the log now says
   whether the cgroup OOM killer fired and whether a process was left. Modules that fail alone at the runner's memory
   (13 GB resident + swap, timeout) are leanchecker-heavy: name them in EXTERNAL_BLOCKERS as infrastructure (they were
   compiled with the Lean kernel in the replay build and checked by nanoda). When 50013710990 completes, re-run
   O-schanuel's failed shards the same way (`lc_from_run=50013710990`, `lc_shards=32`, `kernel_skip=true`).
3. STATE's open question to Alexander (second kernel for the skipped modules) still stands.
4. `validation/EXTERNAL_REPLAY_STATUS.md` not regenerated: `replay_status.py` (all ~350 runs) did not finish in 9 minutes
   at 14:23Z; run it with a longer limit (it also exercises the new shard-only-run crediting for 50064969282).
   Lean judge 50066159195 of a363d61 was still running (checked job) at 14:23Z.
