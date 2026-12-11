import PaperDefs.P03
import Readings.Lat3A
import Closure.GatesA

/-! # Template compiler for blind reader A of paper 3: shared definitions (run 2026-12-11T2228Z, A5 quantum machine)

Anthropic's frozen quantum algorithms (`QL.Common.PolyOracleProgram.Coherent`) write *templates*
(`QL.Common.Template`): circuits on `w` qubits and `r` registers, where a register holds the "other" qubits of the
given circuit `C` (those outside its input and output registers), with four kinds of steps: a gate, a coherent call of
`C°` or `(C°)ᴴ` on chosen input/output qubits and one register, a test of a register for `|0⟩`, and a controlled
exchange of two registers. The oracle answers a template with the outcome of measuring its `w` qubits
(`Template.prob`).

Reader A's quantum machine (`ReaderLat3A.Instr.run`) runs circuits of its own gates whose `call inv off` applies
`unitaryOf D` (or its adjoint) of the given circuit `D` to the contiguous qubits `off, …, off + D.nQubits - 1`.

This file fixes the translation `compile a o h T : ReaderLat3A.Circuit` of a template over reader A's gate set
(`GatesA.readerAGates`, a frozen `QL.GateSet`) when the given circuit has `a` input, `o` output and `h` other qubits,
and the embedding `emb` of template states into reader states. The theorem to reach (assembly, `Assembly.lean`):

  `outProb (some D) (compile a o h T) (fun _ => false) y = T.prob (toFrozen D) (BitVec.ofFnLE y)`

for every well-formed `D` (reader A) and every template `T` well formed for `D`.

Layout of the compiled circuit (`width a o h w r` qubits, no input register, output register = the template's `w`
qubits, so the end measurement reads exactly the template's outcome):
* qubit `i < w`: template qubit `i`;
* register `k < r` owns the block of `N = a + o + h` qubits starting at `slot k 0 = w + k N`; its first `a + o` qubits
  are scratch (always `|0⟩` between steps), qubit `a + o + j` holds bit `j` of the register (`regQ k j`);
* `h` ancillas `anc j = w + r N + j` for the zero test (always `|0⟩` between steps).
-/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

/-- Reader A's gate set as a frozen gate set. -/
abbrev G : Type := GatesA.readerAGates.Gate

/-! ## Layout -/

/-- Qubits of the compiled circuit. -/
abbrev width (a o h w r : ℕ) : ℕ := w + r * (a + o + h) + h

/-- Qubit `j` of the block of register `k`. -/
def slot (a o h w : ℕ) (k j : ℕ) : ℕ := w + k * (a + o + h) + j

/-- Bit `j` of register `k`. -/
def regQ (a o h w : ℕ) (k j : ℕ) : ℕ := slot a o h w k (a + o + j)

/-- Ancilla `j` of the zero test. -/
def anc (a o h w r : ℕ) (j : ℕ) : ℕ := w + r * (a + o + h) + j

lemma regQ_lt {a o h w r k j : ℕ} (hk : k < r) (hj : j < h) : regQ a o h w k j < width a o h w r := by
  unfold regQ slot width
  have : (k + 1) * (a + o + h) ≤ r * (a + o + h) := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  omega

/-- The template state written into the compiled circuit's qubits: template qubits, register bits, zero elsewhere. -/
def place (a o : ℕ) {h w r : ℕ} (p : BitVec w × (Fin r → BitVec h)) : Fin (width a o h w r) → Bool := fun i =>
  if i.val < w then p.1.getLsbD i.val
  else if hk : (i.val - w) / (a + o + h) < r then
    (if a + o ≤ (i.val - w) % (a + o + h) ∧ i.val < w + r * (a + o + h) then
      (p.2 ⟨(i.val - w) / (a + o + h), hk⟩).getLsbD ((i.val - w) % (a + o + h) - (a + o))
    else false)
  else false

/-- The template state read off the compiled circuit's qubits. -/
def dec (a o h w r : ℕ) (x : Fin (width a o h w r) → Bool) : BitVec w × (Fin r → BitVec h) :=
  (BitVec.ofFnLE fun i : Fin w => x ⟨i.val, by unfold width; omega⟩,
   fun k => BitVec.ofFnLE fun j : Fin h => x ⟨regQ a o h w k j, regQ_lt k.isLt j.isLt⟩)

/-- Embedding of template states (amplitudes on `BitVec w × (Fin r → BitVec h)`) into reader A's states: the
amplitude of a basis string is that of the template state it spells if every scratch qubit and ancilla is `0`, and `0`
otherwise. -/
def emb (a o : ℕ) {h w r : ℕ} (Φ : BitVec w × (Fin r → BitVec h) → ℂ) : QState (width a o h w r) := fun x =>
  if x = place a o (dec a o h w r x) then Φ (dec a o h w r x) else 0

/-! ## Running gates and calls (no measurement) -/

/-- Reader A's evolution along gates and calls, with no measurement record (`evolve` with the empty record, for
measurement-free lists; see `Frame.lean`). -/
noncomputable def runOps (O : Option Circuit) (m : ℕ) : List Op → QState m → QState m
  | [], ψ => ψ
  | .gate g qs :: ops, ψ => runOps O m ops (applyMat (gateMat g) qs ψ)
  | .measure _ :: ops, ψ => runOps O m ops ψ
  | .call inv off :: ops, ψ => runOps O m ops (applyCall O inv off ψ)

/-- No measurement in a list of operations. -/
def NoMeas (ops : List Op) : Prop := ∀ op ∈ ops, ∀ q, op ≠ Op.measure q

/-- Flip bit `q` of a basis string. -/
def flipAt {m : ℕ} (x : Fin m → Bool) (q : ℕ) : Fin m → Bool := fun i => if i.val = q then !x i else x i

/-- Exchange bits `i` and `j` of a basis string. -/
def swapBits {m : ℕ} (x : Fin m → Bool) (i j : ℕ) : Fin m → Bool := fun l =>
  if l.val = i then getBit x j else if l.val = j then getBit x i else x l

/-- A basis string of `m` qubits as a bit vector of width `n = m` (bit `i` = qubit `i`). -/
def toBV {m n : ℕ} (e : m = n) (x : Fin m → Bool) : BitVec n := BitVec.ofFnLE fun i => x (Fin.cast e.symm i)

/-! ## Elementary gates on chosen qubits -/

def xop (q : ℕ) : Op := .gate .X ![q]
/-- CNOT, control `c`, target `t`. -/
def cnot (c t : ℕ) : Op := .gate .CNOT ![c, t]
/-- Toffoli, controls `c₁ c₂`, target `t`. -/
def tof (c₁ c₂ t : ℕ) : Op := .gate .Toffoli ![c₁, c₂, t]

/-- Exchange of qubits `i` and `j` (three CNOTs). -/
def swapOps (i j : ℕ) : List Op := [cnot i j, cnot j i, cnot i j]

/-- Exchange of `i` and `j` controlled by `c` (CNOT, Toffoli, CNOT). -/
def fredkin (c i j : ℕ) : List Op := [cnot j i, tof c i j, cnot j i]

/-- `anc (n-1) ⊕= rq 0 ∧ … ∧ rq (n-1)` when the ancillas start at `0` (ladder of Toffolis). -/
def andChain (rq anc : ℕ → ℕ) : ℕ → List Op
  | 0 => []
  | 1 => [cnot (rq 0) (anc 0)]
  | n + 2 => andChain rq anc (n + 1) ++ [tof (rq (n + 1)) (anc n) (anc (n + 1))]

/-- Flip `t` iff the `h` qubits `rq 0, …, rq (h-1)` are all `0`; ancillas `anc 0, …, anc (h-1)` start and end at `0`.
All gates are involutions, so the reversed ladder uncomputes the ladder. -/
def zeroOps (h : ℕ) (rq anc : ℕ → ℕ) (t : ℕ) : List Op :=
  if h = 0 then [xop t] else
    let xs := (List.range h).map fun j => xop (rq j)
    xs ++ andChain rq anc h ++ [cnot (anc (h - 1)) t] ++ (andChain rq anc h).reverse ++ xs

/-- A coherent call on register `k`: exchange the call's input and output qubits with the scratch qubits of the
register's block, call the given circuit on the block, exchange back. -/
def callOps (a o h w : ℕ) (inv : Bool) (ins outs : List (Fin w)) (k : ℕ) : List Op :=
  let sw := (List.finRange ins.length).flatMap (fun i => swapOps (ins.get i).val (slot a o h w k i.val)) ++
    (List.finRange outs.length).flatMap (fun j => swapOps (outs.get j).val (slot a o h w k (a + j.val)))
  sw ++ [.call inv (slot a o h w k 0)] ++ sw

lemma arity_symm (g : G) : (GatesA.idx.symm g).arity = Gates.arity g := by
  obtain ⟨g', rfl⟩ := GatesA.idx.surjective g
  rw [Equiv.symm_apply_apply]
  exact (GatesA.arity_eq g').symm

/-- One template step as reader A's operations. -/
def compileStep (a o h w r : ℕ) : Template.Step w r G → List Op
  | .gate g => [.gate (GatesA.idx.symm g.gate) fun i => (g.qubit (Fin.cast (arity_symm g.gate) i)).val]
  | .call inv ins outs k => callOps a o h w inv ins outs k.val
  | .zero k t => zeroOps h (regQ a o h w k.val) (anc a o h w r) t.val
  | .swap c k k' => (List.range h).flatMap fun j => fredkin c.val (regQ a o h w k.val j) (regQ a o h w k'.val j)

/-- The template as one circuit of reader A for a given circuit with `a` input, `o` output and `h` other qubits. -/
def compile (a o h : ℕ) (T : Template G) : Circuit where
  nQubits := width a o h T.qubits T.registerCount
  nIn := 0
  nOut := T.qubits
  ops := T.steps.flatMap (compileStep a o h T.qubits T.registerCount)

/-! ## Reader A's given circuit as a frozen circuit -/

/-- A reader-A operation as a frozen step on `m` qubits; gates on qubits that are not distinct qubits of the circuit
are the identity for reader A (`applyMat`) and are dropped, as are calls (a given circuit has none). A measurement of a
qubit outside the circuit is dropped too. -/
def toStep (m : ℕ) : Op → Option (Placed m G ⊕ Fin m)
  | .gate g qs =>
      if hq : (∀ i, qs i < m) ∧ Function.Injective qs then
        some (.inl ⟨GatesA.idx g, fun i => ⟨qs (Fin.cast (GatesA.arity_eq g) i), hq.1 _⟩, by
          intro i j hij
          have := hq.2 (Fin.ext_iff.mp hij)
          exact Fin.ext (by simpa using congrArg Fin.val this)⟩)
      else none
  | .measure q => if hq : q < m then some (.inr ⟨q, hq⟩) else none
  | .call _ _ => none

/-- Reader A's given circuit as a frozen `QuantumCircuit` over reader A's gate set. -/
def toFrozen (D : Circuit) : QuantumCircuit G where
  inputQubits := D.nIn
  outputQubits := D.nOut
  otherQubits := D.nQubits - D.nIn - D.nOut
  steps := D.ops.filterMap (toStep (D.nIn + D.nOut + (D.nQubits - D.nIn - D.nOut)))

/-- The frozen image has as many qubits as `D` when `D`'s registers fit. -/
lemma toFrozen_width (D : Circuit) (hreg : D.nIn + D.nOut ≤ D.nQubits) :
    D.nQubits = (toFrozen D).inputQubits + (toFrozen D).outputQubits + (toFrozen D).otherQubits := by
  simp only [toFrozen]; omega

end QA

end
