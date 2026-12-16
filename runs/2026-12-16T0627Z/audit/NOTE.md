# DONE audit over the full CI record (run 2026-12-16T0627Z, STATE 0427Z step 8)

`done_audit.txt` here: `done_audit.py --recent validation/EXTERNAL_REPLAY_STATUS.md` after the status page was
regenerated over all 348 runs (29 coverage-only runs read, listed on its first line). Flags and what each is:

- DONE-OPEN O44 O162 O164 O165 O168. O44: adjudicated by run 0628Z (DONE stands). O162, O164, O165, O168: **tool
  artifact, not open claims of these rows.** Rounds since 2026-12-16 put several rows' claims in one readings file
  (`bigclaims`: Beal, FLT, ERH/RH/GRH, abc, Schanuel in 12 claims; round 2: O168 and O169), and `done_audit.py` takes
  every claim of a readings file named on a row's lines as that row's. The "open" claims listed are the sibling rows'
  (O162's open list is abc, ERH, Schanuel, e/π; O168's is four exponentials and logarithms, row O169). Each row's own
  claims are closed on its line (e.g. O162 Beal 3/3). Fix for the tool (next lock holder, annex LIV): a per-row claim
  map, e.g. the row's claim names as a regex in the row text or a `claims:` field, before the family union.
- DONE-NOGATE O163 (FLT). The gate line exists: replay job 153074994747 of run 49694040536 printed COVERAGE for the
  FLT readings (3 closed), but that run was cancelled (to free runners) with O-flt shard 12 lost, so the status page
  keeps the earlier 49684555138 (proof replay without readings; leanchecker 16/16). The verdict stands on both runs;
  `done_audit.py` reads only the status page's run. A COVERAGE_ONLY dispatch of O-flt would give it a gate line.
- DONE-NOTPASSED O155: O-vc-harda FAILED (shard 4, 2026-12-05) is superseded by O-vc-harda2 (same closures, PASSED).
- NOTDONE-BUT-CI (13): O36 O46 O48 O49 O53 O55 O56 O57 O59 O68 O73 O102 O120: every line PASSED, family union
  complete, finding column "none at statement level" (O102 "minor coverage", closed 8/8 since). Same 13 as on
  2026-12-12 (O9, O16 have since been written DONE). Not adjudicated here: each needs its row text, scope document
  and index gate read (adjudication brief: `runs/2026-12-12T0628Z/adjudication/BRIEF.md`) before any verdict moves.

Lost output, ours: the first run of the audit wrote into this folder while `git pull --rebase --autostash` ran;
autostash replaced the file, the process kept writing into the unlinked inode, and 700 lines were lost (the rerun
from the warm cache took 13 s). Long-running outputs go to the scratchpad and are copied in when complete.
