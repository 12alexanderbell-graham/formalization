# Local tests of the one-kernel route (KERNEL_SKIP=1), run 2026-12-17T0827Z

`fake/` is a tiny outside project (Lean 4.35.0, this repository's Mathlib pin): `Fake.SolA` proves `Fake.target`
through `Fake.Good`; `Fake.SolB` also imports `Fake.Bad`, whose `Fake.bad : False := True.intro` is added past the
elaborator and is NOT in the target's dependencies. `Chal.C` is the frozen challenge. Each test ran
`scripts/external/replay.sh fake work <Sol> Chal.C Fake.target` with PIN_CHECK=0 and NANODA=1 (tools built by the
script), on one work directory, in this order:

| log | mode | expected | result |
|---|---|---|---|
| testB | KERNEL_SKIP=1, KERNEL_SKIP_MODULES=Fake.Bad, SolB | named module skipped; nanoda must reject `Fake.bad` though no target uses it | FAIL: nanoda (exit 101, `assertion failed: self.def_eq(u, v)`) |
| testC | normal, SolA, on the same build | marker found: the skipped modules' build files deleted and rebuilt with the kernel; PASSED | PASSED, leanchecker 3/3 |
| testD | KERNEL_SKIP=1, KERNEL_SKIP_MEM_MB=1, LC_SKIP=1, Good's outputs deleted | Good recompiled: killed past the threshold, recompiled with the kernel skipped; control ok; nanoda every declaration; PASSED-NANODA-ONLY | as expected |
| testE | shard mode, KERNEL_SKIP=1 | leanchecker leaves out Fake.Good | "left out (Lean kernel skipped, nanoda only): Fake.Good", 2 of 2 |
| testF | shard mode, normal, same build | marker: Good deleted and rebuilt with the kernel, leanchecker 3/3 | as expected |
| testA | KERNEL_SKIP=1, KERNEL_SKIP_MEM_MB=1, Good and SolA outputs deleted | both skipped adaptively, PASSED-NANODA-ONLY, leanchecker only Chal.C | as expected |

Planted control (`scripts/external/kernel_skip_control.sh`): run with the real nanoda: ok; with `/bin/false` as
nanoda: FAIL (rejects the well-typed Ctl.good); with `/bin/true`: FAIL (accepts Ctl.bad). Before this run's fix the
control, called by replay.sh with a relative nanoda.json, read an empty config and "passed" because nanoda failed to
parse it (the first testA, replaced); the Ctl.good acceptance check found it.
| testG | as testD, after the export was changed to import the skipped modules too (`lean4export "$SOL" $KS -- …`, so a skipped module outside the solution's own imports can be exported) | PASSED-NANODA-ONLY | as expected (a first try had Good finish with the kernel in 2 s before the 2 s sampler saw it above 1 MB: then it is kernel-checked, and the line said "no module needed the skip", which was true) |

## Red team (one subagent, Opus, given only the sources and these tests) and the fixes
Report summary: (1) demonstrated: a program Closure module, kernel-checked against its imports, can use a PRIVATE
ill-typed instance of a skipped module through instance resolution; `module_consts` lists no internal names, so
nanoda never saw it and the line would end PASSED-NANODA-ONLY. (1b) lean4export prints PANIC and exits 0 on a name it
cannot find or decode. (2) the planted control never ran on the let-fvar fallback nanoda. (3) an outside project's own
options could set debug.skipKernelTC in a normal replay (leanchecker would still catch it). (4) a leanchecker shard
that rebuilt would adaptively skip modules no nanoda checked. (5) wording: "external replay PASSED with KERNEL_SKIP=1".
Fixes, same run: (1) every declaration of every non-Readings program module is exported with its dependencies, one
environment per module, and checked by nanoda (`sorryAx` permitted only there: closures take the frozen challenge
theorems as leaves, as `module_axioms.lean` already does with standard axioms required); (1b) LEAN_ABORT_ON_PANIC=1 and
a PANIC grep fail the export; (2) the control runs on the let-fvar checker before a fallback pass; (3) a replay
lakefile carrying skipKernelTC fails; (4) shards never skip, they only leave out the replay job's marked modules;
(5) reworded. Tests:

| log | mode | expected | result |
|---|---|---|---|
| testH | KERNEL_SKIP=1, KERNEL_SKIP_MODULES=Fake.PrivBad (private ill-typed instance), EXTRA Closure.Priv proving False by instance resolution | FAIL at nanoda on the program module | "FAIL: nanoda on program module Closure.Priv with its dependencies (exit 101)", def_eq assertion |
| testI | same, EXTRA Closure.Ok (does not use the instance) | PASSED-NANODA-ONLY; program module exported and checked | as expected (the unused private instance stays unchecked: nothing checked rests on it) |
| testJ | shard mode, KERNEL_SKIP=1 | leaves out the marked modules, compiles nothing with the kernel skipped | as expected |

The CI runs dispatched before these fixes (50013710990, 50013734008, at d5300832) are not affected by (1): the five
lines' Closure modules import only Mathlib, their Readings and the challenges, so they cannot reach a skipped module.
They are affected by (2) only if their nanoda log shows the let-fvar fallback, and by (4) only if a shard's log lists
modules left out beyond the replay job's list. A reader of those runs checks both.
