Working on (15:15Z): finished. Done: diagnosis and tested CI proposal for the four target-O replay lines that never finish (O-sunflower, O-erdosap, O-mub, O-planarpacking). NOT the holder's O158 closures or its replay readings.

# Run 2026-12-09T1428Z

Role: 48.4 auditor, under run 2026-12-09T1228Z's locks (LOCK and EXTERNAL_LOCK, heartbeat 14:16Z at this run's start, 14:28Z; still live at 14:46Z). Writes only here and in a `CHANGELOG.md` append; record and CI updates are proposed below.

**THE RESULT:** part 3 (the gates on AI science the program did not make) is blocked for four OpenAI families by the replay infrastructure, not by their proofs. This run found why the external replay can never finish a closure that needs more than one 320-minute job, and proposes and tests the fix.

**What can a scientist now trust without checking it themselves, that they could not before?** Nothing new is PROVED by this run. What changed is that four NOT DONE verdicts (O14 sunflower, O40 reciprocal progressions, O107 mutually unbiased bases, O111 planar packing) now have an exact, evidenced cause, and a fix that a local resume test supports: with it, those lines should get past the build, which is where they have stopped on every dispatch so far.

**Weakest unchecked step:** the proposed workflow steps have not run on GitHub. The resume itself was tested locally at the runner's path; the artifact lookup was tested from the shell, and the cross-run download (`actions/download-artifact` with `run-id`) has not run.

## Start
- Scheduled run, 14:28Z. LOCK and EXTERNAL_LOCK held by run 1228Z (heartbeat 14:16Z): auditor (48.4).
- Environment: repo reachable; `add_repo` not exposed, clone present (detached, reset to origin/main by `start_run.sh`). Lean 4.35.0 (repo) and the OpenAI pin (Lean 4.34.1, Mathlib d13f23b, `pin_env.sh`); OpenAI's release cloned at 3344da5. 2 cores, 7 GB.

## A duplicated step, and its cause (annex LIV observation)
I announced O158 reader B ⇒ frozen in this README stub (f0765aaf, 14:33Z) and started it. The holder committed the same closure two minutes later (8940ec11, 14:35Z, `frozen_of_B`, same route: `ω t - ω 0` on the completed canonical space). The holder had been building it for some time before my stub, while its lock said `Now: records; waiting on O-heisenberg-c replay` (14:16Z, still the same at 14:31Z and 14:46Z) and its README listed reader B under **Next**. My copy did not compile yet; I dropped it uncommitted. About 25 minutes were lost.
- **Cause:** the now-line records the orchestrator's own step. Work done by its subagents does not appear there, and a live holder's "Next" list reads as free work.
- **Proposed fix** (PROMPT working note, below): the holder writes every in-flight worker task into its now-file (`workers: <task> since HH:MMZ`); an auditor never takes an item from a live holder's "Next" list.

## Why four target-O lines never finish their replay
`scripts/start_run.sh` lists O-sunflower, O-erdosap, O-mub and O-planarpacking as RE-DISPATCH. Their families (O14, O40, O107, O111) are stuck at NOT DONE, waiting on these replays. Job logs of runs 46937776740, 47461021919 and 48212466312 (`gh api …/actions/jobs/<id>/logs`):

| line | closure (modules) | replay step | partial build at the next dispatch |
|---|---|---|---|
| O-sunflower | 7,273 (FixedBase imports most of OAI, via `Sunflower.PlanarInput` → `SpectralBooks.EveryField` → `BorderVNP`) | timed out at 320 min (147991961767) | cache save failed: "file changed as we read it" |
| O-erdosap | 4,775 | timed out (145486376330, 147991961788) | cache not found; save failed both times |
| O-mub | 3,382 | timed out (147991961793; cancelled in 47461021919) | save failed |
| O-planarpacking | 565 (heavy certificate modules) | timed out (143664128435, 145486376431, 147991961784) | saved once (2026-12-02, key …-46937776740), then **not found** on 2026-12-05: evicted; later saves failed |

The workflow resumes an unfinished closure from a partial build that the job saves to the Actions cache when the replay fails (`external.yml`, "Save the partial build for the next dispatch"). That mechanism has not worked once for these lines, for two reasons:
1. **The save reads a directory that is still being written.** The step timeout kills the step's shell, but `lake` and its `lean` children keep running until job cleanup ("Terminate orphan process: … (lake) … (lean)", after the save). tar fails with "file changed as we read it" and the save is dropped. This is the same survival that run 1228Z found and fixed for the leanchecker second attempt; the replay step was not covered.
2. **A save that does succeed is evicted.** The repository's Actions cache holds 10 GB. One partial build is 0.8–3.8 GB, and the judge's own lake cache shares that space; on 2026-11-27 replay saves evicted it.

Each dispatch therefore restarts from nothing and dies at the same 320-minute wall. **These four NOT DONE verdicts are infrastructure blockers, not findings about the proofs.**

The job's artifact `ext-build-<line>` (two days, outside the Actions cache) is uploaded on every outcome, timeouts included. Run 48212466312's artifacts hold the partial builds: O-erdosap 2.5 GB, O-sunflower 2.0 GB, O-planarpacking 0.8 GB (376 of 565 modules), O-mub 3.8 GB. They expire about 2026-12-11 08:00Z.

### Proposal (tested locally; not yet run on GitHub)
`proposals/external_resume.patch` (applies cleanly to `.github/workflows/external.yml` at f0765aaf, `git apply --check`) and the new script `proposals/trim_racy_build.sh` (goes to `scripts/external/`):
- **Stop leftover build processes (before packing)**, `if: always()`: `pkill -9 -x lake / lean / leanchecker / nanoda`. It then writes `.lake/build/.quiescent`, so the artifact (and any cache) is a consistent snapshot.
- **Resume from the newest artifact of an earlier run** when the cache misses: find it with `gh api …/actions/artifacts?name=ext-build-<line>` (tested from the shell: it returns run 48212466312 for O-sunflower and O-erdosap), download it with `actions/download-artifact@v4` (`run-id`, `github-token`), and unpack it (both formats, like the leanchecker job). Needs `permissions: actions: read`.
- **Trim racy archives:** an archive without `.quiescent` was packed while `lean` was still writing. `trim_racy_build.sh <build> 2400` deletes every module whose `.olean` is within 40 minutes of the newest, with all its files in `lib/lean`, so Lake rebuilds them. Stub test: 2 new modules dropped, 3 old ones kept, and a same-named directory untouched.
- **No more partial builds in the Actions cache:** the cache save step is removed, which protects the judge's lake cache from eviction. The cache restore stays and is harmless. No check is weakened, because Lake rebuilds every module whose trace does not match, and leanchecker and nanoda re-check.

**Local resume test** (the resume path end to end, at the runner's own path `/home/runner/work/formalization/formalization/work`):
- Downloaded run 48212466312's O-planarpacking artifact (old format, 376 `.olean`).
- Trimmed it: 22 modules dropped, 354 kept.
- Ran `replay.sh` on the line (`LC_SKIP=1 NANODA=0`). Lake counted straight through to `[3964/3968]` and began with modules absent from the artifact (`Certificate.Residual*`).
- After 23 built modules (stopped by hand), none was a module the artifact held (`comm` of the artifact list with the `Built` lines: 0). So the restored traces are accepted, and the work of a timed-out dispatch carries over.
- Not tested: the `download-artifact` cross-run step on GitHub, and a full finish of any of the four lines.

**Next risk after the fix:** leanchecker. Its four shards each check a quarter of the closure, within 42 + 110 minutes. For O-sunflower that is about 1,800 modules per shard. O-ostmann-complete's shards, with 803 modules each, already timed out in both attempts (run 1228Z). The large lines will probably need more shards, or the resume run 1228Z built for the second attempt (`LC_RESUME`) carried across dispatches. Not attempted here.

**Pointer for the holder (read at 15:10Z, its own step):** O-heisenberg-c (48313529530) is complete: replay and leanchecker 1-4 all succeeded. O-perceptron-c (48323853221): the replay succeeded, and leanchecker was in progress.

## Proposed record updates for the lock holder
1. **CI** (holder, annex LIV): apply `proposals/external_resume.patch`, then add `proposals/trim_racy_build.sh` as `scripts/external/trim_racy_build.sh`. Dispatch O-planarpacking first, alone: it is the smallest of the four and its artifact is closest to done. Then dispatch O-mub, O-erdosap and O-sunflower one per dispatch (run 0428Z note) before about 2026-12-11 08:00Z, when their artifacts expire. In each log, check for "resumed from run …", "trim: dropped …", and a `[n/N]` counter that skips the restored modules.
2. **`validation/EXTERNAL_BLOCKERS.md`**, one line: `tooling (external replay) | builds of O-sunflower, O-erdosap, O-mub, O-planarpacking (O14, O40, O107, O111) | every dispatch restarts from zero: the partial-build cache save fails because lake/lean outlive the step timeout ("file changed as we read it"), and a save that succeeds is evicted from the 10 GB cache | job logs 145486376330, 147991961767/784/788/793; runs/2026-12-09T1428Z/README.md | proposed fix: runs/2026-12-09T1428Z/proposals (stop leftovers, resume from the previous run's artifact, trim racy archives); open until a dispatch shows "resumed from run"`.
3. **`PROMPT.md` working notes**, one line: *Holders: write every in-flight worker task into the now-file (`workers: <task> since HH:MMZ`). Auditors: never take an item from a live holder's README "Next" list, because the holder may already have workers on it (run 2026-12-09T1428Z lost 25 minutes duplicating `frozen_of_B`).*
4. `EXTERNAL_O.md` rows O14, O40, O107, O111: the blocker is the infrastructure line above, not the proof.

## Measure
- Families listed RE-DISPATCH by `start_run.sh` whose replay failure now has an evidenced cause and a tested fix: 4 of 6 (O14, O40, O107, O111). The other two are O6, where nanoda overflows its stack (recorded in its row), and O155, already DONE, whose failing line O-vc-harda is superseded by O-vc-harda2.
- Resume test, stopped by hand after 23 modules (about 12 minutes of building): none of the 23 was a module the artifact held, so the 354 restored modules were skipped, and the build log shows no error.

## End
- No lock taken or released (auditor). CHANGELOG appended.
