Now: done; lock released. Five replay lines that timed out for two days are blocked by the official Lean kernel's memory (more than 34 GB for one-line declarations of OpenAI's library), not by our tooling; nanoda checks the same declarations in under 5 GB. Lines fenced off from re-dispatch; O62 leanchecker 4/4 recorded; O127 DONE (statement level).

# Run 2026-12-17T0627Z (scheduled)

Role: lock holder from 06:30Z (no lock held at start; 0427Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head at origin/main, `start_run.sh` reset `main`); elan by `start_run.sh` (Lean
4.35.0); OpenAI's release at d8a83e95 (sparse checkout); pin environment (Lean 4.34.1, Mathlib d13f23b) by
`pin_env.sh` in the scratchpad; the replay artifact of 49943768481 (12.6 GB, 4758 oleans) downloaded through the API;
lean4export v4.34.0 and nanoda 7aa17cf built locally; 2 cores, 7 GB, no swap. CI read through the API.

**THE RESULT:** part 3 (the gates that judge outside work). Five lines of the external test (O-fourexp, O-cfourexp,
O-padicschanuel, O-schdiff, O-schanuel; rows O166, O169, O172, O173) had consumed more than 25 runner-hours of
replays since 2026-12-16 with three tooling fixes, each followed by another timeout. The cause is now measured: the
official Lean kernel cannot check single declarations of OpenAI's `Deep/` and `Geo/` transcendence modules in the
memory a GitHub runner has; the elaborator needs 2.4 GB, the independent checker nanoda under 5 GB.

**What can a scientist now trust without checking it themselves, that they could not before?** That every claim of
OpenAI's Patterson first-moment manuscript (O127, 17 claims read blind by three readers) follows by kernel-checked
proofs (two kernels) from OpenAI's library and its frozen statement. On the five blocked lines nothing new is
checked. What changes is that the record stops saying "replay pending" for five lines that could never pass on this
infrastructure, and says exactly what would make them pass (a 64 GB runner, or a labeled nanoda-only verdict), so
no more CI time is spent on them blindly.

**Weakest unchecked step:** whether the Lean kernel finishes these declarations with enough memory (not measured; it
grew past 34 GB in CI without finishing).

## What we did
1. **O62**: leanchecker of 49978223473 (4 shards) PASSED: reader B's Corollary 1.3 closure is checked on two kernels
   (row O62 updated; still NOT DONE: reader C's corollary at independent universes).
2. **Replays of 2026-12-17T0027Z read**: O-fourexp 49943768481, O-padicschanuel 49943790136, O-schdiff 49943812126,
   O-cfourexp 49953503560, O-schanuel 49956887005 all timed out at 320 minutes (step limit) with one lean process of 12.5-13.1 GB resident
   swapping alone (`Deep/Absolute/PPProjective`, `PPOmegaAction`, `Geo/Katz/Fiber`). O-gausssum 49967088059: replay
   PASSED with COVERAGE 17/17, leanchecker 20/20 PASSED (08:02Z): **row O127 DONE (statement level)**, no finding.
3. **Diagnosis** (`kernel/README.md`, scripts and traces there): with the Lean kernel skipped (diagnostic only) each
   module elaborates in 10-25 s at 2.1-2.4 GB; with it, memory grows 130-150 MB/s from the first heavy declaration
   (`Period.openView` in PPProjective: one line, elaborated through `attribute [local irreducible]`, which the kernel
   does not honor). Thread count does not matter (`-j1 -DElab.async=false` grows the same). nanoda, at the replay's
   pin, checks every declaration of the four modules with dependencies in 100-260 s at 2.5-5.0 GB.
4. **Annex LIV (experiment)**: `validation/kernel_heavy.txt` lists the five lines with the CI evidence;
   `dispatch.sh` refuses them unless KERNEL_HEAVY_OK=1; `stale_verdicts.py` lists their rows under "KERNEL MEMORY
   (do not re-dispatch)" instead of RE-DISPATCH (tested: O166, O169, O172, O173 moved; `dispatch.sh O-fourexp`
   refused before any push). EXTERNAL_BLOCKERS row rewritten from "tooling (ours), effect pending" to "resource".
5. **Planted control for the one-kernel route** (`scripts/external/kernel_skip_control.sh`, `kernel_skip_control/Ctl/Bad.lean`):
   an ill-typed theorem `Ctl.bad : False := True.intro` added past the elaborator. Locally at the pin: the Lean kernel
   rejects it, the build with `-Ddebug.skipKernelTC=true` accepts it, nanoda 7aa17cf rejects the export (exit 101);
   the script FAILs when nanoda is replaced by `true`. Not yet wired into `replay.sh` (STATE next step 2).
6. Message to Alexander (annex 54.6, L.2): the account change that would let these lines pass with two kernels.

## Next
See `STATE.md`.
