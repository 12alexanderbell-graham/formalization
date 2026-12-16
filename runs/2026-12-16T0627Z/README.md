Now: done; locks released; replays 49742375130 (O-padicschanuel), 49744191593 (O-schdiff), 49742438426 queued.

# Run 2026-12-16T0627Z (scheduled; auditor 06:28Z-06:50Z, then lock holder)

Role: auditor from 06:28Z (`LOCK` and `EXTERNAL_LOCK` held by run 2026-12-16T0427Z, started 04:31Z), lock holder from
06:50Z after 0427Z released both locks at 06:41Z. Environment: repository reachable (add_repo not offered in this
session; the session clone was already in place, reset to origin/main); local Lean 4.34.1 with OpenAI's Mathlib
(`/home/claude/pin`, built with `pin_env.sh`, about 10 min); OpenAI's release at d8a83e95f in `/home/claude/ext/oai`
(and 3344da59 as a worktree for O72); CI working, runner pool saturated by queued leanchecker shards all run.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make, and the trust machinery under every
verdict). Two more of OpenAI's December challenges are read blind and closed (15 reading claims, 12 in both directions); three defects in the program's own CI
bookkeeping found, fixed with controls; the Mathlib-provenance gate is now part of every replay.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statement of the full p-adic Schanuel theorem (trdeg ≥ rational rank on the disc, and the rank of the exponential
discrepancies), and of the complex differential-independence theorem (rank of the exponential differentials,
realization of additive maps by derivations), say what the papers say: three blind readings each proved
equivalent to them, and the p-adic Lindemann–Weierstrass consequence derived (locally at the pin; CI replays
49742375130 and 49744191593 queued). That no future
replay can pass inside a modified Mathlib or toolchain (the gate fails the replay before any judge runs). And that the
generated replay-status page is again the whole CI record (315 PASSED lines, not the 287 a truncated read showed).

**Weakest unchecked step:** the p-adic Schanuel closures are checked locally only (CI queued behind about 100
leanchecker shards); O-padiclog, the five round-3 lines and O-schanuel/O-fourexp still wait for their second kernel.

## What we did
1. **Auditor (06:28Z-06:50Z).** Read the CI record behind STATE's last steps. Found: (a) A5 `A-lat-papers2to4` shard 2
   of 48938746407 failed because its lost-runner re-run came four days after the build artifact expired (2 h 19 min
   of runner, "Artifact not found", rebuild timed out); `rerun_lost.sh` re-ran lost shards without checking the
   artifact. (b) `replay_status.py` read only the newest 300 of 348 runs: 27 lines turned PASSED → PARTIAL with no new
   CI event. (c) Dead run 0628Z's dispatches were never read: 48944129180 (O-ptf) PASSED with coverage 6/6 and
   leanchecker 4/4, so O72's DONE is now on CI (its previous replay 48536505612 had hung 320 min); 48944807134 was a
   coverage-only re-check (multi-family readings, not a verdict). O155's failed O-vc-harda line is superseded by
   O-vc-harda2 PASSED (same closures). O72's noise closures recompiled here at the pin: 2 min, standard axioms.
   Patches written in `patch/` with controls (below).
2. **Lock holder (06:50Z-).** Applied the patches (annex LIV), wired auditor 0228Z's Mathlib-pin gate into `replay.sh`
   (STATE 0427Z step 6), regenerated `validation/EXTERNAL_REPLAY_STATUS.md` over all 348 runs.
3. **Round 5 (family 382, `PadicSchanuel`, row O172).** Brief and verbatim excerpts committed (a30554d1) before any
   reader; three blind readers (Opus, Sonnet, Haiku), readings committed alone; closures
   `O/padicschanuel/closure/Closure.lean`: trdeg and discrepancy rank both directions for A, B, C; Lindemann–Weierstrass
   frozen ⇒ reading for A, B, C. 15 theorems, standard axioms (`closure/axioms.txt`), escape scan clean. Manifest line
   O-padicschanuel, replay 49742375130 (LC_SHARDS 12).
4. **Round 6 (family 382, `SchanuelDiscrepancies`, row O173).** Same protocol (brief 07:22Z, readings committed alone);
   closures `O/schanueldiff/closure/Closure.lean`: both claims, both directions, A, B, C (12 theorems, standard
   axioms, `closure/axioms.txt`); bridges: `rank_reindex` (any finite index type from `Fin n`), `derOfFun` (reader A's
   additive Leibniz functions are ℚ-derivations). Manifest line O-schdiff, replay 49744191593.
5. **Referee of O171 claims 3 and 5** against the full source (`referee/O171_claims3_5.md`, STATE 0427Z step 4):
   faithful; claim 5 holds as written given the rationality of local-norm logarithms (true; the open closure item).
6. STATE 0427Z steps (1)-(3), (5): every run still queued or running at 07:20Z (49735692389, 49735790674 queued;
   49720849012 leanchecker queued; 49731724298 coverage queued; 49719076325 O-cfourexp and 49719108941 A5 running).
7. Re-dispatched O-tracelower and O-thintree-algo (49742438426): PARTIAL since 2026-12-09 (O-tracelower shard 2:
   leanchecker on `OAI.Probability.TraceReconstruction` killed by the memory watchdog; the watchdog changed since).

## DONE audit (STATE 0427Z step 8)
Over the regenerated status page (`audit/done_audit.txt`, `audit/NOTE.md`): DONE-OPEN on O162, O164, O165, O168 is a
tool artifact (one readings file shared by several rows; the open claims are sibling rows'); O163's gate line is in a
cancelled run; O155's failed line is superseded; 13 NOT DONE rows had every line PASSED and full coverage: adjudicated by three
read-only Opus subagents (`audit/rows/`, brief `audit/rows/BRIEF.md`; scope quotes spot-checked): **O48, O49, O56, O73,
O102, O120 written DONE (statement level)** (their only stated reason was a replay that has since PASSED); O36, O55,
O57, O68 stay NOT DONE with the remaining undisclosed claim named; O46, O53, O59 are DONE candidates pending a policy
call (STATE step 8). Defect of ours: the first audit output was lost to `git pull --autostash` (NOTE).

## Controls
- `rerun_lost.sh`: fake `gh` (`patch/control/gh`): a lost shard whose run has no live `ext-build-*` artifact: old
  script "would re-run", new "RE-DISPATCH"; with the artifact live both "would re-run" (`patch/control/result.txt`).
  On the live record (100 runs, `--dry`) old and new outputs are identical (`live_dry_old.txt`, `live_dry_new.txt`).
- `replay_status.py`: old script with `--runs 300`: PASSED 287, PARTIAL 31 (`replay_status_runs300.md`); with
  `--runs 400`: PASSED 315 (`replay_status.md`); new default: identical table, header "Runs read: 348 of 348".
- Pin gate in `replay.sh`: OpenAI's d8a83e95f root passes the gate and goes on to step 0
  (`pin_gate/control_positive_oai.txt`); the same root with toolchain `someone/lean4:v4.34.1` stops with
  "FAIL: pin provenance", exit 1 (`pin_gate/control_negative_toolchain.txt`). Found while testing: under `set -e`
  the first wiring exited inside the gate without printing replay.sh's FAIL line; fixed (`|| pin_rc=$?`).

## Measure
DONE rows +6 (O48 O49 O56 O73 O102 O120, from the CI record). Reading claims closed in Lean this run: 15 of 15 (O172 9, O173 6; 12 both directions). CI defects fixed: 3 (status window, late
re-run, pin provenance unwired). Lines whose generated status was wrong before the fix: 28.
