# Why five replay lines never finish: the Lean kernel, not the build (run 2026-12-17T0627Z)

Lines O-fourexp, O-cfourexp, O-padicschanuel, O-schdiff, O-schanuel (rows O166, O169, O172, O173) were dispatched at
least five times each between 2026-12-16 and 2026-12-17; every replay timed out at the 320-minute step limit with a
single lean process of 12.5-13 GB resident swapping alone on the 16 GB runner. The 2026-12-16T2027Z watchdog fix did
what it said (no lone process killed before swap was nearly full); the modules still did not finish.

## Method (local, 2 cores, 7 GB, no swap)
- OpenAI's release at d8a83e95 (sparse checkout of the modules), pin environment by `pin_env.sh` (Lean 4.34.1,
  Mathlib d13f23b), the closure's other modules from the replay artifact of 49943768481 (`ext-build-O-fourexp`,
  4758 oleans).
- `memrun.sh <tag> <cap MB> <file> <lean args>`: one `lean` process, RSS sampled every 5 s, killed above the cap.
- `kprobe.sh <path> <name>`: the module with the kernel, without it (`-Ddebug.skipKernelTC=true`, a diagnostic
  only: nothing built this way is evidence), then every declaration of the module (listed by `ListConsts.lean`)
  exported with its dependencies by lean4export v4.34.0 and checked by nanoda 7aa17cf (the replay's pin and
  configuration, one thread, `nanrun.sh`, killed above 5.8 GB).
- The scripts read `KPROBE_DIR` (a directory holding `oai/`, `pin/`, `work/.lake/build` from the artifact,
  `l4e/` and `nan/` built at the pins above, `probe/` with `ListConsts.lean` and the replay's `nanoda.json`).
- Raw traces: `lean_rss_traces.txt` (seconds, MB).

## Results
| module | elaboration only | with the Lean kernel | nanoda (declarations of the module / with dependencies, time, peak) |
|---|---|---|---|
| Deep/Absolute/PPProjective | 15 s, 2.4 GB | past 4.5 GB in 20 s (150 MB/s); CI: about 34 GB, unfinished | 14 / 104,294, 181 s, 4.5 GB (2 threads) |
| Deep/Absolute/PPOmegaAction | 25 s, 2.3 GB | past 4.8 GB in 45 s, same with `-j1 -DElab.async=false`; CI: about 34 GB, unfinished | 17 / 61,450, 235 s, 5.0 GB |
| Geo/Katz/Fiber | 10 s, 2.2 GB | past 4.5 GB in 40 s | 55 / 55,427, 100 s, 2.5 GB |
| Geo/Deligne/MixedLog | 10 s, 2.1 GB | past 4.5 GB in 30 s | 34 / 92,882, 260 s, 3.7 GB |

Bisection of PPProjective: the file cut before `def openView` compiles in 5 s; the file with only `openView` added
blows up. `openView` is one line (`Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))` at a declared type); the file
sets `attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell`, which steers the elaborator's
unfolding; the kernel has no such attribute and unfolds them. nanoda checks `openView` with its 32,740 dependencies in
30 s at 1.5 GB. In PPOmegaAction both `trunc_preserves` and a later declaration blow up (each cut tested alone).

The CI figure "about 34 GB": in 49943790136 the lone PPOmegaAction process (13.1 GB resident) was killed at 1.6 GB
free swap and free swap went back to 22.5 GB, so it held about 21 GB of swap besides its resident set.

## What this changes
- These lines cannot pass on a GitHub-hosted 16 GB runner by any change to the watchdog, swap or thread count.
  `validation/kernel_heavy.txt` lists them; `dispatch.sh` refuses them (KERNEL_HEAVY_OK=1 overrides) and
  `stale_verdicts.py` (in `start_run.sh`) lists them apart from RE-DISPATCH.
- Two routes: (a) a runner with at least 64 GB (self-hosted, or a GitHub larger runner, which needs an organization
  on a paid plan): an account change, so Alexander's (annex 54.6); (b) a labeled one-kernel verdict: build only the
  listed modules with the Lean kernel skipped, require nanoda to check every declaration of them (it does, above),
  exclude them from leanchecker, and report the line as `PASSED-NANODA-ONLY (modules …)`, never `PASSED`.
- Not shown: that the Lean kernel would finish with more memory (OpenAI presumably built these modules on a larger
  machine), or that nanoda accepting these declarations is correct beyond nanoda's own soundness (its planted
  controls run in every replay).
