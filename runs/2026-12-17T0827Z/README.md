Now: one-kernel replays of the five kernel-heavy lines on CI (50013710990, 50013734008): O-padicschanuel and O-fourexp replay jobs PASSED-NANODA-ONLY at 10:00Z (shards running), three still running; route built, tested locally, red-teamed, six holes fixed; PROMPT.md cut from 377 KB to 40 KB (older notes moved verbatim to PROMPT_NOTES.md).

# Run 2026-12-17T0827Z (scheduled)

Role: lock holder from 08:28Z (no lock held at start; 0627Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head at origin/main, `start_run.sh` reset `main`); elan (Lean 4.35.0, 4.34.1
installed for a check); this repository's Mathlib pin from the local cache; lean4export v4.35.0 and nanoda 7aa17cf
built by `replay.sh` in the scratchpad; 2 cores, 7 GB, no swap. CI read and dispatched through the API.

**THE RESULT:** part 3 (the gates that judge outside work). Five lines of the external test, among them OpenAI's
claimed proof of Schanuel's conjecture (O166) and the four exponentials (O169), could never be replayed: single
declarations need more than 34 GB in the official Lean kernel (run 0627Z). This run built the route that checks them
anyway with one independent kernel, labeled as such, and started it on all five.

**What can a scientist now trust without checking it themselves, that they could not before?** Nothing new is
checked yet (the replays run). What changed: a line whose outside modules exceed the runner's memory in the Lean kernel
now gets a replay that ends either FAILED or PASSED-NANODA-ONLY, with the exact modules that rest on nanoda alone named
in the log, instead of a timeout that says nothing; and a planted control shows, on every such run, that the skip
really skipped and that the nanoda in use rejects an ill-typed theorem and accepts a well-typed one.

**Weakest unchecked step:** the modules compiled with the kernel skipped are checked by nanoda only (one kernel); and
whether these five replays build and pass at all (CI running at the end of this run).

## What we did
1. **One-kernel route** (`scripts/external/replay.sh`, `KERNEL_SKIP=1`; `external.yml` input `kernel_skip`;
   `dispatch.sh` `KERNEL_SKIP=1`; `validation/kernel_heavy.txt` fourth field): the lean gate compiles an outside module
   with `-Ddebug.skipKernelTC=true` when it is named (the four measured modules) or when its lean process passes
   18 GB resident + swap (then it is killed and recompiled); never the challenge, never the program's modules. Skipped
   modules go to `.lake/build/.kernel_skipped`; then the planted control, nanoda on the targets plus every public
   declaration of the skipped modules, nanoda on every program Closure/pin module with all its dependencies;
   leanchecker (shards too) leaves the skipped modules out; the job is named `replay-nanoda-only (NAME)`, so
   `replay_status.py` never counts it as PASSED (own table, status PASSED-NANODA-ONLY). Builds travel as
   `extks-build-*`, which no normal replay restores, and a normal replay that finds the marker deletes those modules'
   outputs so Lake rebuilds them with the kernel (Lake's trace does not record the gate's option: shown in testD/testG,
   where dependents were not rebuilt).
2. **Local end-to-end tests** (`runs/2026-12-17T0827Z/kskip/`, a small outside project on this repository's Mathlib
   pin, real lean4export and nanoda): positive (PASSED-NANODA-ONLY), an ill-typed declaration in a named skipped module
   that no target uses (FAIL at nanoda), a private ill-typed instance reached by a closure (FAIL), normal mode after a
   kernel-skip build (outputs deleted, PASSED with leanchecker 3/3), shards (exclusion; no skipping).
3. **Planted control was passing vacuously**: replay.sh gave it a relative config path, the script changed directory,
   nanoda read an empty config and failed, which counted as "rejects". Found by adding the positive twin (nanoda must
   accept `Ctl.good`); fixed; it now FAILs with `/bin/true` and with `/bin/false` as the checker. (Run 0627Z's local
   test had used an absolute path, so this bug existed only in the wiring.)
4. **Red team** (one subagent, sources and tests only): six findings, one demonstrated (a Closure module proves `False`
   through a private ill-typed instance of a skipped module; leanchecker trusts imported types; nanoda never saw it).
   All fixed and re-tested the same run (README of `kskip/`).
5. **Dispatched** 50013710990 (O-schanuel, 32 shards) and 50013734008 (O-fourexp, O-cfourexp, O-padicschanuel,
   O-schdiff, 24 shards) at d5300832, before the red-team fixes. The fixes do not change these five lines' result
   except in two conditions a reader checks in the logs: the let-fvar fallback ran (its control was added later), or a
   shard left out more modules than the replay job (shard skipping was removed later). The lines' closures import only
   Mathlib, their readings and the challenges, so the demonstrated hole cannot apply.
6. **Annex LIV: PROMPT.md 377 KB → 40 KB.** The file was past what a run can read (the Read tool refuses over 256 KB);
   this run could not read it whole either. The ten newest working notes stay; the 368 older ones moved verbatim to
   `PROMPT_NOTES.md` (checked: no line of the old file is missing from the two); rule written at the top of the notes
   section. New note: every planted control needs its positive twin.

7. **First results (10:04Z, `read_kskip.sh 50013734008`)**: O-padicschanuel and O-fourexp replay jobs succeeded:
   match, standard axioms, control ok, nanoda accepted the targets and every public declaration of 7 kernel-skipped
   modules (the four named; `Deep.Absolute.UnitComparison`, `Deep.Frob.RelayEval`, `Deep.Relative.Reflect` killed at
   18.0 GB with the kernel and skipped by the adaptive rule; now named in kernel_heavy.txt), no let-fvar fallback.
   Leanchecker shards (the other modules) and the other three lines were running when this run ended.

## Next
See `STATE.md`.
