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
