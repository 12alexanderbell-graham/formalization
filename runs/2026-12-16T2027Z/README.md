Now: done; lock released at the end of the run; O-vojta 49912274849 PASSED with the Lang closures on the Lean gate (pinned 3/3); O-schanuel 49898947592 (first replay with the watchdog fix) still running at 22:05Z.

# Run 2026-12-16T2027Z (scheduled)

Role: lock holder from 20:31Z (no lock held at start; 1827Z released). Environment: repository reachable (add_repo
not offered; the clone was a detached head at origin/main, `start_run.sh` moved local `main`); elan installed (Lean
4.35.0 for this repository); OpenAI's release at d8a83e95f, sparse (`/home/claude/ext/oai`: docs, CONTENTS, Vojta,
Cotype, the Vojta preprint); pin environment `/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b) built this run;
2 cores, 7 GB. CI: external.yml read and dispatched through the API. Cancelling run 49873516608 was refused by the
session's permission layer (not attempted another way); it runs on with the old watchdog.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). Lang's
geometric conjecture, which OpenAI's scope document says "Lean proves" but no comparator states, is now read blind by
three readers and each reading is derived in Lean from OpenAI's library, so that undisclosed index gap is settled as
"proved in the library, stated by no challenge"; O119 gets its verdict; and the replay infrastructure loses a bug that
killed every module too large for RAM even with 16-19 GB of swap free.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's library
theorem `geometric_and_arithmetic_setup` implies Lang's geometric conjecture exactly as three independent blind
readers of the paper's abstract state it (closed, proper union of the positive-dimensional subvarieties not of general
type), checked by the Lean kernel at OpenAI's pin with standard axioms from the library's `Setup` (and unconditionally on CI,
O-vojta 49912274849); what this still rests on is that the library's `Projective` and `GeneralType` mean what
the words mean.

**Weakest unchecked step:** the definitions behind O167's Lang closure: OpenAI's `GeneralType` (a resolution with an
SNC boundary and `Big` of an `epsilon`-chosen log canonical bundle) has had no fidelity audit and no non-vacuity
example; a junk canonical bundle would make the closed claim trivial.

## What we did
1. **Annex LIV, root cause of the lost transcendence builds** (`scripts/external/replay.sh`, new
   `scripts/external/build_watchdog_test.sh`, `external.yml` runs it before every replay). O-schanuel 49797288389
   (old workflow) reached module 12905 of 12924, then lost eight watchdog kills of four modules that need 14.1-14.5 GB
   each (`Deep/Absolute/PPOmegaAction`, `PPProjective`, `Geo/Deligne/MixedLog`, `Geo/Katz/Fiber`), each running
   alone, with 16-19 GB of the 20 GB swap free; `ChartModel` (14.3 GB) finished in the same run only because a paused
   neighbour existed. The build watchdog's "kill only when swap is nearly full" applied only when another process was
   paused; a lone process was killed at the first pressure. Under the 1827Z memory cgroup the headroom reads near zero
   at the cap, so every module above the cap would be killed. Fixed (alone or not: swap first, kill only below
   1500 MB free swap); the leanchecker watchdog had the same flaw and ran through the one-at-a-time retries, fixed the
   same way. Test: fake meminfo, fake `free`, a fake lean/leanchecker; 4/4 PASS, and the old code fails it (killed
   with 19,980 MB swap free). Dispatched O-schanuel 49898947592 (resumes from 49797288389's artifact).
2. **O119 verdict**: NOT DONE, undisclosed index gap. CONTENTS 122's headline (Lean-linked) claims the uniform
   decoder's quasipolynomial and small-deletion polynomial bounds; scope document 122 (read at the pin) names only the
   paper on sample lower estimates and has no "not formalized" sentence. Everything the Lean states is settled (11/11, two kernels).
3. **O167, family 383 Lang's geometric conjecture** (`runs/2026-12-16T2027Z/O/lang/`): brief committed first (91c0dbf),
   three blind readers (A Opus, B Sonnet, C Haiku) committed alone. Mathlib defines neither projectivity of a scheme
   over a field nor general type, so the brief fixed both as parameters; the readers wrote the rest. Pinned to the
   library's `Projective` and `GeneralType · ∅` by `type_of%` of each reader's theorem (`closure/Pinned.lean`), closed
   3/3 from any `Setup` (`closure/Closure.lean`, standard axioms, compiled here); `closure/Final.lean` applies
   `geometric_and_arithmetic_setup` on CI (line O-vojta extended, run 49901248376).
4. **Coverage gate, library-importing Readings modules** (`replay.sh`, `coverage_check.lean`, `coverage_merge.py`):
   O-vojta 49901248376 PASSED (match, standard axioms, nanoda; `Closure.Lang` 6 and `Closure.LangFinal` 3
   declarations, 0 non-standard, so the Lang closures hold from the library on CI), but its Lean coverage gate did not
   run: `Readings.LangPinned` imports the library and clashed with the challenge module. Such a module is now checked
   without the challenge (the rule Closure modules already had), and the checker prints each claim's declaring module
   (`COVCLAIM`) so the merge accepts one claim seen from two environments and still refuses two claims with one name
   (coverage control 18/18 OK; merge tested both ways). A follow-up dispatch failed on `Final.lean` (missing
   `open CategoryTheory`, never compiled here); fixed and checked locally with the library theorem as `sorry`;
   re-dispatched 49912274849: PASSED, Lean gate `pinned_A/B/C` closed by `Closure.LangFinal.final_A/B/C` (3/6 with the parametric claims, open by design).
5. **Referee** (one reader, Opus) on the library's algebraic-geometry definitions
   (`runs/2026-12-16T2027Z/O/lang/REFEREE_DEFINITIONS.md`): all match the standard notions; the one junk risk, the
   `epsilon` log canonical bundle, is closed in Lean under `Setup` (`generalType_genuine`).
6. **O81**: OpenAI's Cotype library searched for Corollary 1.2 (uniform K-convexity constant from cotype data; metric
   entropy duality): neither is stated, so the undisclosed corollary cannot be closed from the library; verdict stands.

## Not done / next
CI: O-schanuel 49898947592 (does the lone 14 GB module now finish? look for "one lean running alone … letting it swap"
and no `killing` line; its leanchecker shards follow), O-vojta 49912274849 leanchecker shards (12), 49873516608 (old watchdog in the cgroup:
expect kills of modules above about 12.4 GB; it tells whether the runner survives). Then re-dispatch O-fourexp,
O-padicschanuel, O-schdiff with the fix. O167: fidelity audit of the library's `GeneralType`/`Big`/`logCanonicalBundle`
and a non-vacuity example; coverage gate convention for brief-fixed parameters.
