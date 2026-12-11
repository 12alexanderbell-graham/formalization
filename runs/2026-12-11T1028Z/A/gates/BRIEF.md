# Writer brief: reader A's gate set as a frozen `QL.GateSet` (run 2026-12-11T1028Z, A5 papers 2-3 closure gap G6)

Goal. Blind reader A of papers 2-3 fixes the gate set {H, X, CNOT, Toffoli, T, T†} (`ReaderLat3A.Gate`, `gateMat`,
`runs/2026-12-11T0028Z/A/lat3/A/reading.lean`). Anthropic's frozen theorems quantify over every `QL.GateSet` that is
`Standard` (`/home/claude/ext/zeta/lattices/PaperDefs/Common/Circuits.lean`: `GateSet`, `Has`, `Standard`,
`Gates.HasMatrix`; the machine's gates `Crypto.Gate` and `Crypto.Gate.mat` in `CryptoDefs/Foundations.lean` ~line 160:
bit `j` of a `BitVec` index is the gate's qubit `j`). A closure needs reader A's set as a frozen `GateSet` with the
same matrices. Universality and `Computed` will come later from Anthropic's proof modules (replay only); this module
does everything that compiles locally.

Write ONE file `/home/claude/formalization/runs/2026-12-11T1028Z/A/gates/GatesA.lean`, module `Closure.GatesA`,
`import PaperDefs.P03` and `import Readings.Lat3A` only, `namespace GatesA`, containing (names exactly):
1. `toCrypto : ReaderLat3A.Gate → Crypto.Gate × Bool` (H ↦ (h, false), X ↦ (x, false), CNOT ↦ (cnot, false),
   Toffoli ↦ (ccx, false), T ↦ (t, false), Tdg ↦ (t, true): the Bool says "adjoint").
2. `idx : ReaderLat3A.Gate ≃ Fin 6` (H, X, CNOT, Toffoli, T, Tdg ↦ 0..5).
3. `bits {a : ℕ} (x : BitVec a) : Fin a → Bool := fun i => x.getLsbD i`.
4. `readerAGates : QL.GateSet` with `card := 6`, `arity g := (toCrypto (idx.symm g)).1.numQubits`,
   `mat g := if (toCrypto (idx.symm g)).2 then ((toCrypto (idx.symm g)).1.mat)ᴴ else (toCrypto (idx.symm g)).1.mat`,
   and the `unitary` field proved (each of the six matrices is unitary; prove it by computation, e.g. `ext` and
   `fin_cases`/`decide` over `BitVec` indices, `Real.sq_sqrt`, `Complex.ext_iff`).
5. `theorem mat_eq (g : ReaderLat3A.Gate) (x y : BitVec (ReaderLat3A.Gate.arity g)) : ...` — state it per gate if the
   dependent types are easier that way (`mat_eq_H : ∀ x y : BitVec 1, readerAGates.mat (idx .H) x y =
   ReaderLat3A.gateMat .H (bits x) (bits y)`, and the same for X, CNOT, Toffoli, T, Tdg): reader A's matrices are
   exactly the frozen ones under the bit order "qubit j = bit j". If one is false (e.g. a different bit order for CNOT
   or Toffoli, or T† ≠ conj T), STOP and report it with the counterexample: that is a meaning gap.
6. `theorem basic : ∀ g ∈ [Crypto.Gate.h, .x, .cnot, .ccx], readerAGates.Has g.mat` and
   `theorem inverse : ∀ g, readerAGates.Has (readerAGates.mat g)ᴴ` (the fields of `GateSet.Standard`).
7. `theorem has_htc : ∀ g ∈ [Crypto.Gate.h, .t, .cnot], readerAGates.Has g.mat` (the hypothesis of Anthropic's
   universality theorem `QL.GateSet.universalOn_of_has`).

Compile ONLY with `/home/claude/formalization/runs/2026-12-11T1028Z/A/lat3/bridge/compile3.sh Closure.GatesA <absolute
path>` (scratch experiments: module `Scratch.GatesN`, files in /tmp/claude-0/scratchG/). Never `lake build`. No `sorry`,
`axiom`, `native_decide`, `implemented_by`. End with `#print axioms` for every theorem and for `readerAGates`. Reply:
file path, compile result line, one line per theorem (proved / false with counterexample / open with blocker).
