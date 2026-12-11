# Referee: `GatesBC.computed` / `GatesBC.standard` (run 2026-12-11T1628Z)

Hostile referee (Opus, read-only, 2 min), asked about meaning only (the module compiled at the pin with standard
axioms). Verdict: **NO DEFECT**.

1. Orientation: `GatesB.toFrozen` sets frozen `mat i x y := GS.mat g (ofFn bits x) (ofFn bits y)`; the proof calls
   reader B's computability clause with the lists swapped (`hc g (bits y) (bits x)`), which approximates exactly that
   entry (`rfl`). Same numbers.
2. The proof uses reader B's own clause (input `replicate j true`, output reader B's `encRat a ++ encRat b`); the
   decoders invert reader B's `encNat`/`encRat`. The frozen `Computed` cannot be met by junk (the `2^-j` bound against
   the true entries pins `f`), and with finitely many entries one `FP` function and per-entry machines are equivalent.
3. `Admissible` is satisfiable on paper ({H, X, CNOT, Toffoli, T, T†}, `r = 2`); not formalized.
4. Note, not a defect: applying paper 3's frozen theorems to reader B also needs reader B's circuit semantics
   (`Instr`, measurements, ℕ-numbered qubits) against the frozen circuits: separate work (the quantum machine).
5. Every paper-3 frozen theorem checked quantifies `∀ 𝒢 : GateSet, 𝒢.Standard →` (`PaperDefs/P03.lean`), so
   `standard` is the form a closure needs.
