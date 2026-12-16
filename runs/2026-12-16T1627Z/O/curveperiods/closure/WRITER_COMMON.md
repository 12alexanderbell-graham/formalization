# Common rules for the writers of run 2026-12-16T1627Z (O175 reader C)

- Lean 4.34.1, Mathlib d13f23b (OpenAI's pin). Elaborate a file with
  `PIN=/home/claude/pin /home/claude/formalization/scripts/external/writer_check.sh check /home/claude/w <absolute path>`
  (prints errors and `#print axioms` output, then `exit N`; at most two elaborations run at once on this machine, so a
  check may wait; never run `lean` or `lake` directly, never run `mk`, never write into `/home/claude/w`).
- Compiled modules you may import (all in `/home/claude/w`): `Readings.CurveB`, `Readings.CurveC` (the blind readings,
  `runs/2026-12-16T1227Z/O/curveperiods/{B,C}/reading.lean`), `ComparatorChallenges.CurvePeriodApproximation`,
  `ComparatorChallenges.CurvePeriodSubspace` (never both in one file: both declare `curvePeriodField`),
  `Closure.CurveLocal`, `Closure.CurveCover`, `Closure.CurveAlgPoint`, `Closure.CurveSingleChartB`,
  `Closure.CurveAssemblyB`, `Closure.CurveWords`, `Closure.CurvePathsBase`, `Closure.CurvePathsConc`, `Closure.CurveChen`,
  `Closure.CurveChart`, `Closure.CurveApproxB`, `Closure.CurveGen` (sources: `runs/2026-12-16T1227Z/O/curveperiods/closure/`,
  `runs/2026-12-16T1427Z/O/curveperiods/closure/`, `runs/2026-12-16T1627Z/O/curveperiods/closure/GenB.lean`), and the
  skeletons `Closure.CurveDichotomy`, `Closure.CurveCBridge`, `Closure.CurveCBridgeSub` (statements fixed, proofs `sorry`).
- Options: `autoImplicit false` (the check passes it). Final file: no `sorry`, `axiom`, `native_decide`, `admit`; end it
  with `#print axioms` of each main theorem and report the output (standard: propext, Classical.choice, Quot.sound).
- Keep the main theorem's name and statement exactly as given. If a statement is false or not provable as stated,
  stop and report exactly why (a Lean counterexample if possible); do not change it.
- Report: the file path, the check's final output, and one paragraph on the proof.
