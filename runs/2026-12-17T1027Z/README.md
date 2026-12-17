Now: all five kernel-heavy replay jobs PASSED-NANODA-ONLY (match, standard axioms, nanoda; 7 modules on nanoda alone); their leanchecker shards run, and O-fourexp shard 6 FAILED on memory (two more modules too large for leanchecker on the runner); ~~O-fourexp, O-cfourexp, O-padicschanuel complete with every leanchecker shard~~ (wrong: shards had not started; `read_kskip.sh` fixed); STATE.md 428 KB → 15 KB with every prose check reading the moved history; the route to a second kernel for the 7 skipped modules (an independent checker from the Lean Kernel Arena) was refused by the environment and needs Alexander's call.

# Run 2026-12-17T1027Z (scheduled)

Role: lock holder from 10:30Z (no lock held at start; 0827Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head and a divergent shallow `main`, `start_run.sh` reset it; a local backup branch
`backup-local-main` keeps the old pointer); elan, Lean 4.35.0; 2 cores, 7 GB, no swap. CI read through the API.
**Auto mode refused one step:** building the kefir checker (github.com/dmitrykorolev/kefir) from source in the
session. Not worked around (not on CI either); recorded below as Alexander's decision.

**THE RESULT:** part 3 (the gates that judge outside work). OpenAI's claimed proofs of Schanuel's conjecture (O166),
the four exponentials and its complex form (O169) and the p-adic Schanuel theorem (O172) now replay through match,
standard axioms and nanoda on every declaration (leanchecker shards running; one failed on memory), with 7 modules the official Lean kernel
cannot hold in a 16 GB runner, which rest on nanoda alone.

**What can a scientist now trust without checking it themselves, that they could not before?** That the Lean
statements OpenAI gives for the four exponentials (real and complex), the p-adic Schanuel theorem, the differential
form and Schanuel's conjecture over ℂ are proved from the standard axioms as far as one
independent kernel (nanoda) can tell for 7 modules and two kernels for every other module; before this run these
lines had only timeouts.

**Weakest unchecked step:** the 7 modules `Deep.Absolute.PPOmegaAction`, `PPProjective`, `UnitComparison`,
`Deep.Frob.RelayEval`, `Deep.Relative.Reflect`, `Geo.Deligne.MixedLog`, `Geo.Katz.Fiber` (252 declarations) are
checked by one kernel only.

## What we did
1. **Read the one-kernel replays** (`scripts/external/read_kskip.sh 50013710990 50013734008`, 10:40Z): O-schanuel
   replay job PASSED-NANODA-ONLY (32 shards: 3 done, the rest queued/running); O-padicschanuel, O-fourexp, O-cfourexp
   PASSED-NANODA-ONLY ~~with every leanchecker shard succeeded~~ (wrong, see item 4); O-schdiff replay job still running at 11:20Z. Every passing
   line: planted control ok (Lean kernel rejects `Ctl.bad`, kernel-skipped build accepts it, nanoda accepts `Ctl.good`
   and rejects `Ctl.bad`), the same 7 skipped modules (4 named, 3 by the 18 GB rule at about 18.0 GB), no let-fvar
   fallback, so the red-team fixes made after dispatch do not change these verdicts. Rows O166, O169, O172, O173 of
   `validation/EXTERNAL_O.md` updated; they stay NOT DONE (second kernel missing). `EXTERNAL_REPLAY_STATUS.md`
   regenerated.
2. **Second kernel for the skipped modules, route found, step refused.** The Lean Kernel Arena (arena.lean-lang.org,
   repository leanprover/lean-kernel-arena, round of 2026-12-16) lists 47 checkers; several are independent
   implementations with no wrong verdict on its soundness and completeness tests that finish Mathlib in little memory:
   kefir (Rust, 1.0 GB on Mathlib, re-derives recursors, evaluator-based conversion), leck-kernel (Rust, 1.6 GB),
   gruszka (Rust, NbE, 1.8 GB), tenet (C#, written from the type theory, reads lean4export NDJSON). kefir reads
   lean4export formats 3.1.0/3.2.0, the export nanoda already checks in `replay.sh`. A checker with a different
   conversion algorithm (kefir's evaluator, gruszka's NbE) is the kind most likely to finish where the C++ kernel's lazy
   delta reduction blows up (0627Z: `Period.openView` unfolds what the source made `local irreducible`). lean4lean was
   ruled out: its README says it is derived directly from the C++ kernel and shares its algorithms. Building kefir in
   the session was refused by auto mode; the route is written as a decision for Alexander (STATE, "Open questions").
3. **Annex LIV: STATE.md readable again** (subagent, verified here): 428 KB → 15 KB; older content verbatim in
   `STATE_HISTORY.md` (missing old lines: 0, checked by multiset; 8 added lines: banner, pointer, two repeated
   headings, blanks). Every check that read STATE.md now reads both: `check_headline_mentions.py` (its controls now
   plant into whichever file holds the anchor section, and a new control plants at the end of each file),
   `check_stale_status.py`, `check_status_lines.py`, `check_stale_necessity.py` (so `check_necessity_prose.py`),
   `check_promotion_copy.py`, `precheck_citations.py`, `precheck_names.py`, `check_commit_msg.py`'s scanned list, and
   `StatementDeps.lean` (CI only). Each python check gives the same findings before and after; a defect planted only in
   STATE_HISTORY.md is caught by each extended check. `StatementDeps.lean` is checked by CI on this run's final push.
4. **Correction (11:55Z): item 1's "every leanchecker shard succeeded" was wrong.** A run's shards start only after
   every replay job of the run has finished; at 10:40Z O-schdiff's replay job was still running, so no line had a shard
   job, and `read_kskip.sh` treated "no shard job" as "no failed shard". At 11:55Z: all five replay jobs
   PASSED-NANODA-ONLY (O-schdiff included); O-fourexp shard 6 of 24 FAILED on memory (leanchecker exit 137 on
   `Deep.Lisse.BaseTransport` and `Modularity.LLC.DOrdinary`, first attempt and the one-at-a-time retry; both were
   compiled with the Lean kernel in the replay build and checked by nanoda, so they have two kernel checks, but not
   leanchecker's); every other shard running or queued. Fixed: `read_kskip.sh` now prints `NOT PASSED (replay job: …)`
   when a line has no shard job or any shard not succeeded. Rows corrected with the wrong words struck through.
   The records (LEDGER, CHANGELOG) carry the correction as appended lines.
5. **CI of this run's push** be29724 (Lean judge 50041484394): the checked job's step 9 (statement dependencies,
   `StatementDeps.lean`, which now reads STATE_HISTORY.md) passed at 11:50Z.
