Now: the leanchecker second attempts of the five kernel-heavy OpenAI lines were being killed by our own first attempt's
leftover `replay.sh`, not by OpenAI's proofs or the runner; the cause is found, fixed, confirmed on CI (the fix found 6
processes of the first attempt in its cgroup and left 0), and every affected shard is re-running with the fix.

# Run 2026-12-17T1427Z (scheduled)

Role: lock holder from 14:31Z (no lock held at start; 1227Z released at 14:23Z). Environment: repository reachable
(add_repo not offered; the clone was a detached head on a stale `main`, reset to origin/main by `start_run.sh`, every
local commit on origin); elan, Lean 4.35.0; OpenAI's release cloned at the pin 3344da5 in the scratchpad (for
`family_map.py`); 2 cores, cgroup v1 (so `cgroup.kill` could not be tested locally; CI exercised it). CI read through
`gh api`. Auto mode refused nothing.

**THE RESULT:** part 3 (the gates that judge outside work): the independent second kernel (leanchecker) on OpenAI's
five largest proofs had been failing for a reason inside our own replay tool; that reason is now found, fixed and seen
working on CI, so the coming leanchecker results on these lines will be about OpenAI's proofs.

**What can a scientist now trust without checking it themselves, that they could not before?** That a leanchecker
failure on an outside line means leanchecker (or the runner's memory) rejected or could not finish that module, not
that our previous attempt was still running and killed it: the second attempt now starts only after every process of
the first is gone (checked for 5 s), and a test with the old behaviour as control runs on every second attempt.

**Weakest unchecked step:** unchanged: the 7 kernel-skipped transcendence modules (252 declarations) rest on nanoda
alone; and the leanchecker shards of O-fourexp, O-schanuel, O-cfourexp, O-padicschanuel, O-schdiff are re-running.

## What we did
1. **Read 50064969282** (O-fourexp shards 3, 6, 8, 14 with 1227Z's `lc_run` fix). All four failed. Shards 3, 8, 14:
   "before the second attempt: leanchecker processes 0", and a second later `lc_run_test.sh` counted a live
   leanchecker that none of its fakes was (FAIL, second attempt never ran). Shard 6: the test passed, then
   `BaseTransport` and `DOrdinary` died with 137 while the cgroup's `oom_kill` stayed 0 and no watchdog line of the
   second attempt was printed. Every first attempt had been stopped at 42 min inside the one-module retry loop.
2. **Cause.** GitHub stops a timed-out step's shell but not what it started. The workflow killed `lc_batch`, `xargs`,
   `leanchecker` by name, never `replay.sh`. The first attempt's `replay.sh`, alive in its retry loop, started the
   next module's leanchecker after the kill; its watchdog subshell, also alive, counted that process plus the second
   attempt's and killed the larger as "parallel". This explains every observation of 1227Z's record too (its "two
   leanchecker processes during a one-module retry"); 1227Z's explanation (a leanchecker left under a killed
   `timeout`) was a real defect, fixed then, but not this one. Same pattern in all 11 failed O-fourexp shards of
   50013734008 and all 12 failed O-schanuel shards of 50013710990 (first attempt stopped at 42 min; failures only
   137 or 124, 48 module failures; no kernel rejection anywhere).
3. **Fix** (annex LIV): `scripts/external/stop_step_tree.sh` kills every process in the earlier step's memory cgroup
   (`cgroup.kill`, else SIGKILL to `cgroup.procs`, repeated), then by name including `replay.sh`, then requires 5 s
   with no replay process alive (exit 1 otherwise). Used before the leanchecker second attempt and in the replay job's
   stop step (the same by-name kill there could let `replay.sh` start another `lake` while the build is packed).
   Test `scripts/external/stop_step_tree_test.sh`: an orphaned fake `replay.sh` that keeps starting fake
   leancheckers; control: the old by-name kill leaves one running (local: PASS, control 1); fix: nothing restarts.
   `lc_run_test.sh` now counts its own fakes only (the machine is checked by `stop_step_tree.sh` first); the control
   of the old `lc_run` still fails it.
4. **CI.** Run 50077866163 (fix 2463ce2): `stop_step_tree: cgroup /sys/fs/cgroup/replay-build holds 6 processes of
   the earlier step` → 0, nothing restarted: the orphan existed and the fix removes it. But the new test's control
   failed on the runner (fake leanchecker was a copy of `sleep`, which ran nothing there), and the test gated the
   step, so six second attempts failed on the test. Fixed (9a74d25: C fake; a failure of this test is a warning, the
   stop script's exit gates). Old and broken runs force-cancelled (`cancel` left them queued for minutes;
   `force-cancel` worked). Re-dispatched with the fix: **50088862016** (O-fourexp, 19 shards), **50088880776**
   (O-schanuel, 29 shards), **50088900527** (O-cfourexp, O-padicschanuel, O-schdiff, 24 each), all on the build
   artifacts of 50013734008 / 50013710990 (expire 2026-12-19 ~10:00Z).
5. `validation/EXTERNAL_REPLAY_STATUS.md` regenerated over every run (it took ~40 min; 1227Z's 9-minute limit was too
   short); the shard-only re-runs are credited to their original runs as designed.
6. Lean judge 50066159195 (a363d61): checked job, nanoda 4/4, leanchecker 4/4 PASSED; work job still running at 15:30Z. The judge of this run's records commit (50089772676, 51cccf9) was still queued at 16:20Z behind the leanchecker shards (three runs of up to 8 shards each fill the runner pool): read it next run.

## Measure
Leanchecker failures on outside lines explained by a defect of our own tooling: 23 shard failures (48 module failures) of the
two one-kernel runs, all reclassified from "runner memory" to "ours, fixed". Processes of a stopped first attempt
left alive at the start of a second attempt: 6 → 0 (CI 50077866163).

## Next
1. Read 50088862016 first (O-fourexp; all 8 first attempts timed out and their second attempts were running at 16:19Z, logs not readable until a job ends): in each second attempt, the
   `stop_step_tree` lines (processes found, 0 left), the test's PASS lines (control 1 on the runner now), and per
   failed module whether it is a rejection (exit 1), a timeout (124) or a kill (137 with `oom_kill` count). A module
   that still fails alone after the fix goes to EXTERNAL_BLOCKERS as leanchecker-heavy; then O-schanuel and the three
   others. When a line's shards are all ok, `read_kskip.sh` it and update its row (O166, O169, O172, O173).
2. STATE's open question to Alexander (second kernel for the 7 skipped modules) still stands.
3. Closure queue (`stale_verdicts.py`): O74's k-set corollary is an index overstatement already recorded (index check,
   third pass); O62 reader C at independent universes needs a reduction of the commutator estimate to small Hilbert
   spaces (downward direction), not a one-run item.
