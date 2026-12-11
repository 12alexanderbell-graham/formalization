# Referee brief: is reader C's reading vacuous? (run 2026-12-11T0228Z, A5 papers 2, 3, 4)

Run 2026-12-11T0028Z (auditor) found that reader C (Haiku) modelled algorithms non-uniformly in all four A5 papers and
proved its paper-1 Theorem 1.1 reading outright with a zero-work "algorithm" (`runs/2026-12-11T0028Z/A/lat1/referee/CRef1.lean`).
Task per paper: prove ONE named headline reading of reader C outright (standard axioms only, no use of any frozen
statement or other reading), by a witness that does no real work (hard-wires the answer, a decoder that ignores the
machine, a step count written by hand), or show it is not vacuous (reply with the reason: which part of reader C's
model forbids the cheat). Compile: `scripts/external/mk_module.sh /home/claude/lat-work <Module> <abs path> /home/claude/pin-lat`
(Lean 4.34.1, Mathlib d13f23b; first compile the reading itself as `Readings.LatNC`). One compile at a time.
No sorry/axiom/native_decide. End with `#print axioms`.
