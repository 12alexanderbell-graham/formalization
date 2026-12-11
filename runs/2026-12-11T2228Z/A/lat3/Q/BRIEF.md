# Writers' brief: template compiler for reader A of paper 3 (run 2026-12-11T2228Z, A5, the quantum machine)

Committed with the stubs before the writers run.

## Why

A5 (Anthropic's `lattices`) is NOT DONE mainly because of one link: the frozen quantum claims of papers 1-3 speak of
Anthropic's programs that write *templates* and get their measured outcomes from an oracle
(`QL.Common.PolyOracleProgram.Coherent`, `PaperDefs/Common/Circuits.lean` lines 480-590 in
`/home/claude/outside/z23/lattices`), while blind reader A's quantum machine (`runs/2026-12-11T0028Z/A/lat3/A/reading.lean`,
sections 2 and 4, module `Readings.Lat3A`, namespace `ReaderLat3A`) writes its own circuits and runs them with
`Instr.run`, a call being `applyCall (some D) inv off`. The first half of the simulation is quantum: every template
must become one reader-A circuit with the same outcome law. That is this round. (The classical half, simulating the
frozen program on reader A's stack machine, is a later round.)

## The objects (read `Iface.lean` first: every definition is there)

- `QA.compile a o h T`: the template `T` (frozen, over reader A's gate set `GatesA.readerAGates`) as a reader-A circuit,
  for a given circuit with `a` input, `o` output, `h` other qubits. Layout: template qubits `0..w-1` (also the output
  register), then one block of `N = a + o + h` qubits per register (`slot k j`; scratch `j < a + o`, register bit `j`
  at `regQ k j = slot k (a + o + j)`), then `h` ancillas `anc j`.
- `QA.emb a o Φ`: a template state `Φ : BitVec w × (Fin r → BitVec h) → ℂ` as a reader state: amplitude `Φ (dec x)` on
  basis strings `x` with every scratch qubit and ancilla `0`, else `0`.
- `QA.runOps O m ops ψ`: reader A's evolution along gates and calls (`applyMat`, `applyCall`), measurements skipped.
- `QA.toFrozen D`: reader A's given circuit as a frozen `QuantumCircuit` (gates on invalid qubit lists dropped: reader
  A's `applyMat` is the identity there).
- Frozen step semantics: `QL.Common.Template.Step.matrix C s` (Circuits.lean ~line 545); `Template.final`, `.prob`.
- Conventions: reader A's `applyMat U qs ψ x = ∑ z, U (x|qs) z * ψ (x[qs := z])` (rows are outputs); frozen
  `onQubits U q x y = if AgreeOff q x y then U (pick q x) (pick q y) else 0` and `(M *ᵥ Φ) p = ∑ q, M p q * Φ q`; bit
  `i` of a `BitVec` (`x[i]`, `getLsbD`) is qubit `i`. `GatesA.mat_eq` (module `Closure.GatesA`) says reader A's gate
  matrices are the frozen set's, bit `j` = qubit `j`.

## The theorems (statements fixed; prove them, do not change them)

| writer | file (module `QA.<File>`) | theorems |
|---|---|---|
| W1 | `Frame.lean`, then `Assembly.lean` | `runOps_append`, `evolve_append_noMeas`, `noMeas_compile`, `init_emb`, `prob_of_emb`; then `compile_prob` from the step lemmas (use them as they are: their files hold `sorry` until the other writers finish) |
| W2 | `Perm.lean`, then `StepSwap.lean` | `xop_apply`, `cnot_apply`, `tof_apply`, `swapOps_apply`, `fredkin_apply`; then `swap_step` |
| W3 | `StepZero.lean` | `zero_step` (use W2's `Perm` statements as given) |
| W4 | `Unitary.lean`, then `StepGate.lean` | `unitary_eq`, `unitary_input`; then `gate_step` (both are `applyMat` ↔ `onQubits` with `GatesA.mat_eq`) |
| W5 | `StepCall.lean` | `call_step` (use `Perm` and `Unitary` statements as given) |

The orchestrator checked each statement by hand (each is true for the reasons in its file's docstring or this brief):
the gate, exchange and zero-test steps hold with no hypothesis (an exchange of a register with itself compiles to
gates on repeated qubits, which reader A's `applyMat` treats as the identity; with `h = 0` a register is `BitVec 0`,
always `0`, and the zero test is one NOT); the call step needs `WellFormed D` because the frozen call matrix only has
entries between states with equal input bits, so `unitaryOf D` must preserve input qubits (`unitary_input`).

If you find a statement false, stop and report a counterexample (Lean if you can) instead of changing it.

## Rules

- Edit only your own files. Put helper lemmas in your file (namespace `QA`, names prefixed by your writer letter if
  they could clash, e.g. `w2_getBit_flipAt`). Do not edit `Iface.lean`.
- No `axiom`, `opaque`, `native_decide`, `implemented_by`; no `sorry` at the end. `#print axioms` each main theorem at
  the end of the file: only `propext`, `Classical.choice`, `Quot.sound`.
- Compile with `./qcheck.sh <File>.lean` in this folder: it compiles your one file against a read-only snapshot of
  the stubs (`/home/claude/lat-stub`), so other writers' half-finished files never break your build. Two compile
  slots are shared by all writers (`flock`); a compile takes about one to three minutes. Do not run `lake build`.
- Machine: 2 cores, 7 GB, shared by five writers. Keep `simp` sets small; avoid `decide` on large `Fin` spaces.
- Useful library: Mathlib at `/home/claude/pin-lat/.lake/packages/mathlib` (Lean 4.34.1); Anthropic's sources at
  `/home/claude/outside/z23/lattices` (read only `PaperDefs/`, `CryptoDefs/` for definitions). Do not read any other
  folder of this repository except `runs/2026-12-11T0028Z/A/lat3/A/reading.lean` and `runs/2026-12-11T1028Z/A/gates/`.
- Reply with: theorems proved (names), line count, compile result line of `qcheck.sh`, any statement you believe is
  false (with the reason).
