# Red team of `coverage_check.lean` (run 2026-12-10T0028Z)

A fresh subagent (Opus), given the checker and its control only, attacked the checker after this run's first three
fixes. Harness: `bash run_case.sh <caseDir>` (builds the case in core Lean, runs `#closure_coverage`, then the
replay's axiom gate `module_axioms.lean` on the closure module; `CHK=<file>` picks the checker). `got.txt`: output of
the checker it attacked; `got_patched.txt`: its own patched copy (`patched/`, not adopted as is).

Holes it reproduced, and what the run did (checker of commit after 54663386; each now NOT CLOSED, rerun here):
- **caseU, survived every judge:** `isDefEq` postponed `max 1 ?v =?= u`, `withNewMCtxDepth` dropped it, so a
  closure at `Sort (max 1 v)` closed a claim for every `Sort u` that is false at u = 0. Fixed: `processPostponed
  (mayPostpone := false)` after every match. Control R16.
- **caseS, survived every judge:** a Readings theorem named like the target was taken as the frozen target when the
  challenge was not imported. Fixed: names among the arguments are frozen only outside program modules; replay.sh
  imports the challenge module in every coverage environment.
- **caseC, survived every judge:** a non-target challenge helper proved from a sorry'd theorem of another challenge
  module was taken as proved (the sorry walk stopped at the challenge module). Fixed: non-target challenge theorems
  are frozen only if `usesNonStd` (all modules, verified targets as leaves) finds no non-standard axiom.
- **caseA, caught by the axiom gate only:** closures using sorry'd helpers or other lines' targets in the proof,
  opaque values, program axioms, `native_decide`. Fixed in the count as well (`closureUsesSorry` walks challenge
  modules with targets as leaves; opaque values and program axioms count). Control R17.
- **caseA, claims never counted:** `private` theorems, Prop-valued axioms and sorry'd Prop-valued defs in Readings
  modules. Now counted.
Held (no change): caseH (readings as hypotheses, bound variables, proof-irrelevant sorry, `X ↔ X`, look-alike
instances, wrong-direction implications), caseV. False negatives in caseN (conservative) left as they are.
