# Writer brief (run 2026-12-11T0228Z, A5 paper 4 bridges)

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin-lat`; compiled modules in
  `/home/claude/lat-work` (`PaperDefs.*`, `CryptoDefs.*`, `Readings.Lat4A`, `Readings.Lat4B`, `Bridge4.Defs`,
  `Bridge4.GaussIface`). Frozen sources: `/home/claude/ext/z23/lattices/PaperDefs/` (read-only).
- Compile one module: `scripts/external/mk_module.sh /home/claude/lat-work Bridge4.<Name> <absolute path of your file> /home/claude/pin-lat`
  (from `/home/claude/formalization`). Deprecation warnings are fine. Compile your own module only; do not
  rebuild or edit any other module or file.
- Statements: copy them verbatim from `Bridge4Iface.lean` (same names, namespace `Bridge4`); helper lemmas are free.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`. End the file with `#print axioms` for each theorem.
- If a statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can).
- The machine has 2 cores and 7 GB shared by five writers: one compile at a time, no `lake build`.

Writers: W1 `Bridge4.Lambda` (lambda1_A/B, clog_A, largestExponent_A/B, noiseRate_A); W2 `Bridge4.Ndmin`
(ndmin_A/B); W3 `Bridge4.Gauss` (gauss_A/B of `Bridge4GaussIface.lean`); W4 `Bridge4.Lwe` (lwe_A/B, importing
`Bridge4.GaussIface`); W5 `Bridge4.Regev` (regev_A/B, importing `Bridge4.GaussIface`).
