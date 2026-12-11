# Writer brief (run 2026-12-11T1028Z, A5 paper 3 definitional bridges)

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin-lat`; compiled modules in
  `/home/claude/lat-work` (`PaperDefs.*`, `CryptoDefs.*`, `Readings.Lat3A`, `Readings.Lat3B`, `Closure.Bridge3Defs`,
  `Closure.Bridge3Iface`). Frozen sources (read-only): `/home/claude/ext/zeta/lattices/PaperDefs/P03.lean`,
  `PaperDefs/Common/{Lattices,Probability,Programs,Circuits,Encodings}.lean`. Readings (read-only):
  `/home/claude/formalization/runs/2026-12-11T0028Z/A/lat3/A/reading.lean` (namespace `ReaderLat3A`),
  `.../B/reading.lean` (`ReaderLat3B`). Helper definitions: `.../runs/2026-12-11T1028Z/A/lat3/bridge/Bridge3Defs.lean`.
  Mathlib source: `/home/claude/pin-lat/.lake/packages/mathlib` (search it with Grep).
- Interface (statements to prove): `/home/claude/formalization/runs/2026-12-11T1028Z/A/lat3/bridge/Bridge3Iface.lean`.
  Copy your statements verbatim (same names, `namespace Bridge3`, the same `open` lines); start your file with
  `import Closure.Bridge3Defs` (NOT the Iface module, whose names would clash). Helper lemmas are free; prefix their
  names with your module tag to avoid clashes.
- Compile ONLY through the slot wrapper (two compiles at a time on 2 cores / 7 GB shared by six writers):
  `/home/claude/formalization/runs/2026-12-11T1028Z/A/lat3/bridge/compile3.sh Closure.Bridge3<Name> <absolute path of your file>`
  It prints errors, the exit code and an axioms summary. Deprecation warnings are fine. Never run `lake build`; do not
  edit any file but your own. For quick experiments use small scratch files compiled the same way under a scratch
  module name `Scratch.<Name>N` (files in `/tmp/claude-0/scratch3/`).
- No `sorry`, `axiom`, `native_decide`, `implemented_by`. End the file with `#print axioms` for each theorem.
- If a statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can). A false
  bridge is a meaning gap between Anthropic's frozen definitions and the paper as read blind: report it, do not
  weaken the statement.
- Reply with: file path, compile result line, one line per theorem (proved / false / open with the exact blocker).

Writers (files in the bridge folder):
- W1 `Closure.Bridge3Basic` (`Bridge3Basic.lean`): indep_det, lattice_A, lattice_B, dual_A, dual_B, shortDual_A,
  shortDual_B, boundsA, probB, digits_B, digits_A.
- W2 `Closure.Bridge3Grid`: gauss_A, gauss_B, adv_A, adv_B.
- W3 `Closure.Bridge3Sivp`: succMin_A, succMin_B, sivp_A, sivp_B, kernel_A, kernel_B, sivpKernel_A, sivpKernel_B,
  kernel_integral.
- W4 `Closure.Bridge3LweA`: lweAt_A, finds_A, advLWE_A, failC_A.
- W5 `Closure.Bridge3LweB`: lweAt_B, unif_B, finds_B, advLWE_B.
- W6 `Closure.Bridge3CondB`: failC_B, condSIVP_B.
