# Writer brief (run 2026-12-11T0628Z, A5 paper 2 definitional bridges)

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin-lat`; compiled modules in
  `/home/claude/lat-work` (`PaperDefs.*`, `CryptoDefs.*`, `Readings.Lat2A`, `Readings.Lat2B`, `Closure.Bridge2Defs`,
  `Closure.Bridge2Iface`). Frozen sources (read-only): `/home/claude/ext/zeta/lattices/PaperDefs/P02.lean`,
  `PaperDefs/Common/{Lattices,Encodings,Probability,Programs}.lean`. Readings (read-only):
  `runs/2026-12-11T0028Z/A/lat2/A/reading.lean` (namespace `ReaderLat2A`), `.../B/reading.lean` (`ReaderLat2B`).
- Interface (statements to prove): `runs/2026-12-11T0628Z/A/lat2/bridge/Bridge2Iface.lean`. Copy your statements
  verbatim (same names, namespace `Bridge2`, `open QL QL.Common QL.P02 QL.Euclid Matrix`); start your file with
  `import Closure.Bridge2Defs` (NOT the Iface module). Helper lemmas are free; prefix their names with your tag.
- Compile ONLY through the slot wrapper (at most two compiles at once on 2 cores / 7 GB shared by six writers):
  `runs/2026-12-11T0628Z/A/lat1/bridge/compile1.sh Closure.Bridge2<Name> <absolute path of your file>`
  (from `/home/claude/formalization`). Never `lake build`; edit no file but your own (scratch files under a scratch
  module name `Scratch.<Tag>N` in your own scratch path are fine).
- No `sorry`, `axiom`, `native_decide`, `implemented_by`. End the file with `#print axioms` for each theorem.
- If a statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can). A false
  bridge is a meaning gap: report it, never weaken the statement. If a statement is true but you cannot finish it,
  leave it out of your file and name the exact missing step.
- Reply with: file path, compile result line, one line per theorem (proved / false / open with the exact blocker).

Writers (tag, module, theorems):
- V1 `Closure.Bridge2Basic`: lat_A, lat_B, min_A, min_B, filt_A, filt_B, svp_A, sivp_A, sivp_B, cvp_A, cvp_B, gap_A.
- V2 `Closure.Bridge2Nd`: nd_A, nd_B, hsvp_A, hsvp_B, hsvpDual_A, hsvpDual_B.
- V3 `Closure.Bridge2Eta`: eta_A, eta_B, cover_A, cover_B.
- V4 `Closure.Bridge2Sis`: sis_A, sis_B, gapB_defect.
- V5 `Closure.Bridge2RlA`: rl_A, rlSupp_A.
- V6 `Closure.Bridge2RlB`: rl_B, rlSupp_B, hnfInj_B.
