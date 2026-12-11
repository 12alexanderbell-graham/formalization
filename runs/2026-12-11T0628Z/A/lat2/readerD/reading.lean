import Mathlib

/-!
Reader D.  Corollary 18.2 of "Approximate search SVP reduces to SIS and SIVP and, quantumly,
to LWE and GapSVP" (paper p. 77), read from the PDF excerpt only.

Layout: (1) encodings and bit lengths, (2) lattices, minima, Definition 1.2, GapSVP,
(3) gates and gate sets, (4) circuits, advice, Definition 19.1, solvers, (5) the algorithm model,
(6) the hypotheses on the gate set, (7) the claim, (8) ambiguities / junk values / hygiene.
-/

namespace ReaderLat2D

open Classical

/-! ## 1. Encodings (Section 2.1: "the bit length ... is the number of bits of its binary encoding")

All encodings are self-delimiting (prefix-free), so that concatenation is injective.
A natural number is written with its binary digits (least significant first), each digit `b`
as the pair `[true, b]`, closed by a single `false`.  Length `2 * (number of binary digits) + 1`. -/

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- Sign bit, then the absolute value. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Numerator and denominator in lowest terms. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- A list: its length, then its entries. -/
def encList {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  encNat l.length ++ l.flatMap f

/-- A square rational matrix: its size, then its entries row by row. -/
def encMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  encNat n ++ (List.finRange n).flatMap
    (fun i => (List.finRange n).flatMap (fun j => encRat (B i j)))

/-! ## 2. Lattices (Sections 1.1, 2.1, Definition 1.2) -/

/-- The lattice `L = B ℤⁿ` of a matrix `B ∈ ℚ^{n×n}` (vectors are columns), in Euclidean `ℝⁿ`.
Used only for nonsingular `B`, as "in rank n" demands. -/
def latticeOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ z : Fin n → ℤ, ∀ i, v i = ∑ j, (B i j : ℝ) * (z j : ℝ)}

/-- The `j`-th column of a rational matrix as a vector of Euclidean space. -/
noncomputable def colVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => (V i j : ℝ))

/-- Successive minimum `λ_i(L)` (`i` counted from 1): the least `r` such that the vectors of `L`
of norm at most `r` span a space of dimension at least `i`. -/
noncomputable def succMin {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : ℝ :=
  sInf {r : ℝ | i ≤ Module.finrank ℝ (Submodule.span ℝ {v | v ∈ L ∧ ‖v‖ ≤ r})}

/-- `λ_1(L)`. -/
noncomputable def lam1 {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n))) : ℝ := succMin L 1

/-- Definition 1.2: linearly independent `v_1, …, v_n ∈ L` approximate the filtration by minima of
`L` within `γ` if every `x ∈ L` is a real linear combination of those `v_i` with `‖v_i‖ ≤ γ ‖x‖`. -/
def ApproxFiltration {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n)))
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (γ : ℝ) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
    ∀ x ∈ L, x ∈ Submodule.span ℝ {w | ∃ i, w = v i ∧ ‖v i‖ ≤ γ * ‖x‖}

/-- GapSVP_γ (Section 1.1), instance: a nonsingular basis `B` and a rational `d > 0`.
"the answer YES if λ₁(L) ≤ d, and NO if λ₁(L) > γd; if d < λ₁(L) ≤ γd, both answers are correct."
So YES (`true`) is correct exactly when `λ₁ ≤ γ d`, and NO (`false`) exactly when `d < λ₁`. -/
def GapSVPCorrect {N : ℕ} (γ : ℝ) (B : Matrix (Fin N) (Fin N) ℚ) (d : ℚ) (ans : Bool) : Prop :=
  (ans = true → lam1 (latticeOf B) ≤ γ * d) ∧ (ans = false → (d : ℝ) < lam1 (latticeOf B))

/-- The binary encoding of a GapSVP instance (the list "basis, d"); γ is a parameter of the
problem and not part of the instance. -/
def encInstance {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) (d : ℚ) : List Bool := encMat B ++ encRat d

/-! ## 3. Qubits, gates, gate sets (Section 19.1)

Qubits are indexed by `ℕ`; all of them start in `|0⟩`.  A computational basis state is the finite
set of qubits that are in state 1, and a (not necessarily normalized) pure state is a finitely
supported function on basis states.  A qubit that has never been touched is a fresh qubit. -/

/-- Unnormalized pure states of the qubits `0, 1, 2, …`, almost all of them in `|0⟩`. -/
abbrev QState := Finset ℕ →₀ ℂ

/-- Squared norm. -/
noncomputable def qweight (ψ : QState) : ℝ := ψ.sum (fun _ a => Complex.normSq a)

/-- All qubits in `|0⟩`. -/
noncomputable def vac : QState := Finsupp.single ∅ 1

/-- A gate: a matrix on `arity` qubits (rows = output basis state, columns = input basis state). -/
structure Gate where
  arity : ℕ
  mat : Matrix (Fin arity → Bool) (Fin arity → Bool) ℂ

/-- The gate uses its `i`-th qubit only as a control: it is block diagonal in that qubit. -/
def Gate.IsControl (g : Gate) (i : Fin g.arity) : Prop :=
  ∀ x y : Fin g.arity → Bool, x i ≠ y i → g.mat x y = 0

noncomputable def Gate.hadamard : Gate :=
  ⟨1, Matrix.of fun x y => (if x 0 = true ∧ y 0 = true then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ)⟩

def Gate.not : Gate := ⟨1, Matrix.of fun x y => if x 0 ≠ y 0 then 1 else 0⟩

/-- Controlled NOT, qubit 0 the control and qubit 1 the target. -/
def Gate.cnot : Gate :=
  ⟨2, Matrix.of fun x y => if x 0 = y 0 ∧ x 1 = xor (y 1) (y 0) then 1 else 0⟩

/-- Toffoli, qubits 0 and 1 the controls and qubit 2 the target. -/
def Gate.toffoli : Gate :=
  ⟨3, Matrix.of fun x y =>
    if x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = xor (y 2) (y 0 && y 1) then 1 else 0⟩

/-- Basis state `S` with the bits of the qubits `qs i` replaced by `x i`. -/
def replaceBits {k : ℕ} (S : Finset ℕ) (qs : Fin k → ℕ) (x : Fin k → Bool) : Finset ℕ :=
  (S \ Finset.univ.image qs) ∪ (Finset.univ.filter (fun i => x i = true)).image qs

/-- Apply the gate to the qubits `qs 0, …` (meaningful when these are distinct):
`|S⟩ ↦ ∑_x U(x, S|qs) |S with x on qs⟩`, extended linearly. -/
noncomputable def applyGate (g : Gate) (qs : Fin g.arity → ℕ) (ψ : QState) : QState :=
  ψ.sum (fun S a => ∑ x : Fin g.arity → Bool,
    Finsupp.single (replaceBits S qs x) (g.mat x (fun i => decide (qs i ∈ S)) * a))

/-- Apply gate number `g` of the gate set `G` to the qubits listed in `qs`.  If there is no such
gate, the number of qubits is wrong or they are not distinct, nothing happens. -/
noncomputable def applyGateIdx (G : List Gate) (g : ℕ) (qs : List ℕ) (ψ : QState) : QState :=
  match G[g]? with
  | some gt =>
      if qs.length = gt.arity ∧ qs.Nodup then applyGate gt (fun i => qs.getD i 0) ψ else ψ
  | none => ψ

/-- Unnormalized projection on "qubit `q` has value `b`" (one outcome of a measurement). -/
noncomputable def proj (q : ℕ) (b : Bool) (ψ : QState) : QState :=
  ψ.filter (fun S => decide (q ∈ S) = b)

/-! ## 4. Circuits (Section 19.1) -/

/-- "a sequence of gates and of measurements of single qubits". -/
inductive Op where
  | gate (g : ℕ) (qs : List ℕ)
  | meas (q : ℕ)

/-- A circuit on the qubits `0, …, nq - 1`, with its input register and its output register
("a fixed list of qubits"). -/
structure Circuit where
  nq : ℕ
  inReg : List ℕ
  outReg : List ℕ
  ops : List Op

/-- "The size of a circuit is the number of its qubits, gates and measurements." -/
def Circuit.size (C : Circuit) : ℕ := C.nq + C.ops.length

/-- Well-formed over the gate set `G`: registers are lists of distinct qubits of the circuit; every
gate exists and acts on the right number of distinct qubits; "an input register ... is used only as
a control, and a measured qubit is afterward used only as a control". -/
def Circuit.WellFormed (G : List Gate) (C : Circuit) : Prop :=
  C.inReg.Nodup ∧ C.outReg.Nodup ∧ (∀ q ∈ C.inReg, q < C.nq) ∧ (∀ q ∈ C.outReg, q < C.nq) ∧
  (∀ (t g : ℕ) (qs : List ℕ), C.ops[t]? = some (Op.gate g qs) →
    ∃ gt : Gate, G[g]? = some gt ∧ qs.length = gt.arity ∧ qs.Nodup ∧ (∀ q ∈ qs, q < C.nq) ∧
      ∀ i : Fin gt.arity,
        (qs.getD i 0 ∈ C.inReg ∨ Op.meas (qs.getD i 0) ∈ C.ops.take t) → gt.IsControl i) ∧
  (∀ (t q : ℕ), C.ops[t]? = some (Op.meas q) →
    q < C.nq ∧ q ∉ C.inReg ∧ Op.meas q ∉ C.ops.take t)

/-- The basis state of the input register holding `x` ("the input is written into the input
register"): bit `i` of `x` on qubit `inReg[i]`; a shorter `x` is padded with zeros, and bits of `x`
beyond the register are not written. -/
def Circuit.inputSet (C : Circuit) (x : List Bool) : Finset ℕ :=
  (((C.inReg.zip x).filter (fun p => p.2)).map (fun p => p.1)).toFinset

/-- Start of a run: input written, advice qubits in a fresh copy of the advice `adv`
(a state of the advice qubits, see `CircuitWithAdvice`), all other qubits in `|0⟩`. -/
noncomputable def Circuit.initState (C : Circuit) (adv : QState) (x : List Bool) : QState :=
  adv.mapDomain (fun S => S ∪ C.inputSet x)

/-- One operation on the list of branches (one unnormalized state per sequence of outcomes). -/
noncomputable def Op.step (G : List Gate) : Op → List QState → List QState
  | Op.gate g qs, l => l.map (applyGateIdx G g qs)
  | Op.meas q, l => l.flatMap (fun ψ => [proj q false ψ, proj q true ψ])

/-- The branches at the end of the circuit. -/
noncomputable def Circuit.run (G : List Gate) (C : Circuit) (init : QState) : List QState :=
  C.ops.foldl (fun l o => o.step G l) [init]

/-- The values of the output register in a basis state. -/
def Circuit.outBits (C : Circuit) (S : Finset ℕ) : List Bool :=
  C.outReg.map (fun q => decide (q ∈ S))

/-- Probability that the output of a run on input `x` with advice `adv` is `y`: all qubits of the
output register are measured at the end (for those already measured this repeats the outcome). -/
noncomputable def Circuit.outProb (G : List Gate) (C : Circuit) (adv : QState) (x y : List Bool) :
    ℝ :=
  ((C.run G (C.initState adv x)).map
    (fun ψ => qweight (ψ.filter (fun S => C.outBits S = y)))).sum

/-- "A circuit with quantum advice is a circuit together with a state of some of its qubits";
"the advice may be empty" (`advQubits = ∅`, `adv = vac`).  Each run uses a fresh copy, so runs are
independent.  Corollary 18.2 does not use this notion (see the comment block). -/
structure CircuitWithAdvice where
  circuit : Circuit
  advQubits : Finset ℕ
  adv : QState

def CircuitWithAdvice.Valid (G : List Gate) (A : CircuitWithAdvice) : Prop :=
  A.circuit.WellFormed G ∧ (∀ q ∈ A.advQubits, q < A.circuit.nq ∧ q ∉ A.circuit.inReg) ∧
  (∀ S ∈ A.adv.support, S ⊆ A.advQubits) ∧ qweight A.adv = 1

/-- `D°`: the circuit with its measurements removed. -/
def Circuit.removeMeas (C : Circuit) : Circuit :=
  { C with ops := C.ops.filter (fun o => match o with | Op.gate _ _ => true | Op.meas _ => false) }

/-- Definition 19.1: `V` is a unitary implementation, for inputs of bit length at most `b`, of an
algorithm whose output on input `x` is `y` with probability `dist x y`: no measurements, no advice,
input register only a control, and the measured output register has the distribution `dist x`. -/
def IsUnitaryImplementation (G : List Gate) (V : Circuit) (dist : List Bool → List Bool → ℝ)
    (b : ℕ) : Prop :=
  V.WellFormed G ∧ (∀ q, Op.meas q ∉ V.ops) ∧
    ∀ x : List Bool, x.length ≤ b → ∀ y : List Bool, V.outProb G vac x y = dist x y

/-- A solver for GapSVP_γ in rank `N` "as a circuit for the instances of bit length at most `b`":
a circuit (no quantum advice; classical advice is part of the circuit) with one output bit such
that for every instance `(B, d)` of rank `N` and bit length at most `b`, its answer (`true` = YES)
is correct with probability at least 2/3, the probability being over the run of the circuit. -/
def SolvesGapSVP (G : List Gate) (C : Circuit) (N : ℕ) (γ : ℝ) (b : ℕ) : Prop :=
  C.WellFormed G ∧ C.outReg.length = 1 ∧
  ∀ (B : Matrix (Fin N) (Fin N) ℚ) (d : ℚ), B.det ≠ 0 → 0 < d →
    (encInstance B d).length ≤ b →
    (2 / 3 : ℝ) ≤
      (if GapSVPCorrect γ B d true then C.outProb G vac (encInstance B d) [true] else 0) +
      (if GapSVPCorrect γ B d false then C.outProb G vac (encInstance B d) [false] else 0)

/-- How a circuit is handed to an algorithm: its description, as a bit string. -/
def encOp : Op → List Bool
  | Op.gate g qs => true :: (encNat g ++ encList encNat qs)
  | Op.meas q => false :: encNat q

def encCircuit (C : Circuit) : List Bool :=
  encNat C.nq ++ encList encNat C.inReg ++ encList encNat C.outReg ++ encList encOp C.ops

/-! ## 5. The algorithm model

"A quantum algorithm is a classical algorithm that may generate circuits, run them on fresh qubits
... and read the outcomes.  In its running time, preparing a qubit counts as one step, and so does
reading, writing or applying a gate or a measurement."

A program is a finite list of instructions, fixed before the input.  Its classical memory is a
family of stacks of bits (only the finitely many stacks named in the program are ever used; two
stacks already give a Turing machine tape).  The quantum memory is the qubit register of Section 3.
A gate or a measurement is applied to the qubits whose numbers are the current *heights* of the
named stacks; every instruction is one step. -/

inductive Instr where
  /-- push `b` on stack `s`, go to the next instruction -/
  | push (s : ℕ) (b : Bool)
  /-- pop stack `s`; jump to `jE` if it was empty, else to `jF`/`jT` according to the bit -/
  | pop (s : ℕ) (jE jF jT : ℕ)
  /-- apply gate number `g` to the qubits numbered by the heights of the stacks `addr` -/
  | gate (g : ℕ) (addr : List ℕ)
  /-- measure the qubit numbered by the height of stack `a`; jump to `jF`/`jT` by the outcome -/
  | meas (a : ℕ) (jF jT : ℕ)

abbrev Program := List Instr

structure Cfg where
  pc : ℕ
  stk : ℕ → List Bool

/-- A program halts when its program counter leaves the program. -/
def Halted (P : Program) (c : Cfg) : Prop := P[c.pc]? = none

/-- One step of one branch.  A branch is a classical configuration with the unnormalized state
that belongs to the outcomes so far; a measurement splits it in two.  Halted branches stay. -/
noncomputable def stepBranch (G : List Gate) (P : Program) (br : Cfg × QState) :
    List (Cfg × QState) :=
  match P[br.1.pc]? with
  | none => [br]
  | some (Instr.push s b) =>
      [({ pc := br.1.pc + 1, stk := Function.update br.1.stk s (b :: br.1.stk s) }, br.2)]
  | some (Instr.pop s jE jF jT) =>
      match br.1.stk s with
      | [] => [({ pc := jE, stk := br.1.stk }, br.2)]
      | b :: r => [({ pc := if b then jT else jF, stk := Function.update br.1.stk s r }, br.2)]
  | some (Instr.gate g addr) =>
      [({ pc := br.1.pc + 1, stk := br.1.stk },
        applyGateIdx G g (addr.map (fun a => (br.1.stk a).length)) br.2)]
  | some (Instr.meas a jF jT) =>
      [({ pc := jF, stk := br.1.stk }, proj (br.1.stk a).length false br.2),
       ({ pc := jT, stk := br.1.stk }, proj (br.1.stk a).length true br.2)]

/-- All branches after `T` steps on the given input: the input is on stack 0 (first bit on top),
all other stacks are empty, all qubits are in `|0⟩`. -/
noncomputable def runProg (G : List Gate) (P : Program) (input : List Bool) (T : ℕ) :
    List (Cfg × QState) :=
  (fun l => l.flatMap (stepBranch G P))^[T]
    [({ pc := 0, stk := Function.update (fun _ => []) 0 input }, vac)]

/-- The output of a halted branch is the content of stack 1 (first bit on top). -/
def Cfg.output (c : Cfg) : List Bool := c.stk 1

/-- Probability that after `T` steps the program has halted with an output satisfying `good`. -/
noncomputable def probOutput (G : List Gate) (P : Program) (input : List Bool) (T : ℕ)
    (good : List Bool → Prop) : ℝ :=
  ((runProg G P input T).map
    (fun br => if Halted P br.1 ∧ good br.1.output then qweight br.2 else 0)).sum

/-- Every run (every sequence of outcomes of nonzero probability) has halted within `T` steps. -/
def HaltsWithin (G : List Gate) (P : Program) (input : List Bool) (T : ℕ) : Prop :=
  ∀ br ∈ runProg G P input T, br.2 ≠ 0 → Halted P br.1

/-- A program without quantum instructions (a deterministic classical algorithm). -/
def Program.IsClassical (P : Program) : Prop :=
  ∀ ins ∈ P, (∃ s b, ins = Instr.push s b) ∨ (∃ s jE jF jT, ins = Instr.pop s jE jF jT)

/-! ## 6. The standing assumptions on the gate set (Section 19.1) -/

/-- The basis state of qubits `0..k-1` with bits `y`. -/
def bitsSet {k : ℕ} (y : Fin k → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun i => y i = true)).image (fun i : Fin k => (i : ℕ))

/-- "universal: on some fixed number of qubits, at least two, every unitary operator is, up to a
global phase, a limit of products of gates of the gate set". -/
def Universal (G : List Gate) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ U ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (w : List (ℕ × List ℕ)) (c : ℂ), ‖c‖ = 1 ∧ (∀ o ∈ w, ∀ q ∈ o.2, q < k) ∧
      ∀ x y : Fin k → Bool,
        ‖c * (w.foldl (fun ψ o => applyGateIdx G o.1 o.2 ψ) (Finsupp.single (bitsSet y) 1))
              (bitsSet x) - U x y‖ ≤ ε

/-- "the entries of the matrices of these gates can be computed with additive error at most 2^{-j}
in time polynomial in j": by one classical program, given the gate number, the row, the column and
`j`, which outputs rational real and imaginary parts. -/
def EntriesComputable (G : List Gate) : Prop :=
  ∃ (P : Program) (p : Polynomial ℕ), P.IsClassical ∧
    ∀ (g : ℕ) (gt : Gate), G[g]? = some gt → ∀ (x y : Fin gt.arity → Bool) (j : ℕ),
      ∃ a b : ℚ, ‖gt.mat x y - ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ (1 / 2 : ℝ) ^ j ∧
        ∀ br ∈ runProg G P
            (encNat g ++ encList (fun t => [t]) (List.ofFn x) ++
              encList (fun t => [t]) (List.ofFn y) ++ encNat j) (p.eval j),
          Halted P br.1 ∧ br.1.output = encRat a ++ encRat b

/-- "a fixed finite gate set that contains the Hadamard, NOT, controlled-NOT and Toffoli gates and
the inverse of each of its gates, and that is universal", with computable entries. -/
def GateSetOK (G : List Gate) : Prop :=
  (∀ g ∈ G, g.mat ∈ Matrix.unitaryGroup (Fin g.arity → Bool) ℂ) ∧
  Gate.hadamard ∈ G ∧ Gate.not ∈ G ∧ Gate.cnot ∈ G ∧ Gate.toffoli ∈ G ∧
  (∀ g ∈ G, (⟨g.arity, g.mat.conjTranspose⟩ : Gate) ∈ G) ∧
  Universal G ∧ EntriesComputable G

/-! ## 7. Corollary 18.2 -/

/-- "Let n ≥ 2 and m ≥ max{n, 50} be integers, and let γ′ ≥ 1 be rational with γ′ ≤ 1.1^m and
(7 γ′ m^{3/2})^{n/m} ≤ 0.2 √m." -/
def Hyp (n m : ℕ) (γ' : ℚ) : Prop :=
  2 ≤ n ∧ max n 50 ≤ m ∧ 1 ≤ γ' ∧ (γ' : ℝ) ≤ (1.1 : ℝ) ^ m ∧
  (7 * (γ' : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) ^ ((n : ℝ) / (m : ℝ)) ≤ 0.2 * Real.sqrt m

/-- "Given m, γ′, a solver ... as a circuit ..., and a basis": the input of the algorithm. -/
def algInput {n : ℕ} (m : ℕ) (γ' : ℚ) (C : Circuit) (B : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  encNat m ++ encRat γ' ++ encCircuit C ++ encMat B

/-- The output encodes `n` vectors (the columns of a rational matrix) that approximate the
filtration by minima of `L = B ℤⁿ` within `γ`. -/
def GoodOutput {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (γ : ℝ) (out : List Bool) : Prop :=
  ∃ V : Matrix (Fin n) (Fin n) ℚ, out = encMat V ∧ ApproxFiltration (latticeOf B) (colVec V) γ

/-- On this input the program halts within `T` steps in every run and, with probability at least
`1 - 2^{-n}` over its run, outputs vectors approximating the filtration by minima within `γ`. -/
def Finds (G : List Gate) (M : Program) {n : ℕ} (m : ℕ) (γ' : ℚ) (C : Circuit)
    (B : Matrix (Fin n) (Fin n) ℚ) (T : ℕ) (γ : ℝ) : Prop :=
  HaltsWithin G M (algInput m γ' C B) T ∧
  1 - (1 / 2 : ℝ) ^ n ≤ probOutput G M (algInput m γ' C B) T (GoodOutput B γ)

/-- **Corollary 18.2.**  For the fixed gate set `G`: there are a polynomial `φ`, a quantum
algorithm `M` (with its time polynomial `p` and the constant `K` of the `O`), such that for all
`n, m, γ′` as in `Hyp`, every circuit `C` that solves GapSVP_{γ′} in rank `m + 1` on the instances
of bit length at most `φ(m + b₀)`, and every nonsingular `B ∈ ℚ^{n×n}`, the algorithm, given
`m, γ′, C, B`, finds with probability at least `1 - 2^{-n}` vectors that approximate the filtration
by minima of `B ℤⁿ` within `K n √(m log m) γ′`, in time `p(m + size C + b₀ + bitlength B)`.
In particular: for every constant `c` there are `Kc, Kc'` such that whenever `γ′ ≤ n^c` there is
an admissible `m ≤ Kc n`, and with it the factor is `Kc' n^{3/2} √(log n) γ′`. -/
theorem reading_cor_18_2 :
    ∀ G : List Gate, GateSetOK G →
      ∃ (φ : Polynomial ℕ) (M : Program) (p : Polynomial ℕ) (K : ℝ),
        (∀ (n m : ℕ) (γ' : ℚ), Hyp n m γ' →
          ∀ C : Circuit, SolvesGapSVP G C (m + 1) (γ' : ℝ) (φ.eval (m + (encRat γ').length)) →
          ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
            Finds G M m γ' C B
              (p.eval (m + C.size + (encRat γ').length + (encMat B).length))
              (K * n * Real.sqrt (m * Real.logb 2 m) * γ')) ∧
        (∀ c : ℝ, ∃ (Kc : ℕ) (Kc' : ℝ), ∀ (n : ℕ) (γ' : ℚ),
          2 ≤ n → 1 ≤ γ' → (γ' : ℝ) ≤ (n : ℝ) ^ c →
          ∃ m : ℕ, m ≤ Kc * n ∧ Hyp n m γ' ∧
            ∀ C : Circuit, SolvesGapSVP G C (m + 1) (γ' : ℝ) (φ.eval (m + (encRat γ').length)) →
            ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
              Finds G M m γ' C B
                (p.eval (m + C.size + (encRat γ').length + (encMat B).length))
                (Kc' * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 n) * γ')) := sorry

/-!
## 8. Ambiguities, choices, junk values, hygiene

### Order of quantifiers
`∀ G (gate set), ∃ φ M p K, ∀ n m γ′ C B`.  The paper fixes one gate set for the whole text
(Section 19.1, "a fixed finite gate set"), so the claim is read for every gate set meeting the
stated conditions; `φ`, the algorithm, its time polynomial and the constant of `O(·)` are chosen
after the gate set and before every input (`n`, `m`, `γ′`, the circuit, the basis).  The paper does
not say whether the `O`-constant may depend on the gate set; here it may (it cannot be told apart
once the gate set is fixed).  The algorithm is not told `n` separately: it is the size of the basis.
In the "in particular" sentence, `c` comes first, then the constants `Kc` (for `m = O_c(n)`) and
`Kc'` (for `O_c(n^{3/2} √log n γ′)`), then `n, γ′`, then the choice of `m` ("one can take m"), which
must satisfy the hypotheses of the corollary; the same `φ`, algorithm and time polynomial are used.
`c` is any real; for `c < 0` there is no `γ′ ≥ 1` with `γ′ ≤ n^c`, so nothing is claimed.

### Polynomials
`φ` and `p` have natural coefficients.  No loss: the claim is existential in both, and replacing a
polynomial by a larger one only strengthens the hypothesis on the solver (for `φ`) or weakens the
time bound (for `p`).  "polynomial in m, the size of the circuit and the bit lengths of γ′ and of
the basis" is read as one polynomial evaluated at the sum of the four numbers; this is the same
class as polynomials in four variables.  The time polynomial is fixed with the algorithm, before
the input.

### Bit length
The paper only says "the number of bits of its binary encoding".  I fixed one self-delimiting
encoding (Section 1 of the file); its length is within a constant factor (plus a constant) of any
usual binary encoding, which `φ` and `p` absorb.  `b₀ = (encRat γ′).length`.  The bit length of a
GapSVP instance is that of the list (basis, d); `γ′` is a parameter, not part of the instance.
`m` is given in binary; since time polynomial in `m` is allowed and `n ≤ m`, unary would be the same.

### GapSVP, solver
Section 1.1 as printed: YES if `λ₁ ≤ d`, NO if `λ₁ > γ d`, both correct if `d < λ₁ ≤ γ d`; hence
`GapSVPCorrect`.  Every input (nonsingular `B ∈ ℚ^{N×N}`, rational `d > 0`) is an instance; there is
no promise.  "in rank m + 1": bases are nonsingular matrices in `ℚ^{(m+1)×(m+1)}`.  A solver answers
correctly "with probability at least 2/3" for every instance, the probability over its own run.
"as a circuit for the instances of bit length at most φ(m + b₀)": this is required only for those
instances; on longer ones nothing is assumed (the input register may be shorter than the input,
then only a prefix is written).  One output qubit, `true` = YES.

### Advice
Theorem C says "as a circuit, copies of its advice"; Corollary 18.2 says only "as a circuit", and
its time bound names "the size of the circuit" and no number of copies.  So the solver of the
corollary is read as a circuit without quantum advice.  By Section 19.1 classical advice "can be
written into the circuit by NOT gates", and the circuit is arbitrary (non-uniform), so classical
advice is covered.  The other reading (solver with quantum advice, copies handed to the algorithm)
would be a stronger claim; it is not what is printed.  `CircuitWithAdvice` records the notion of
Section 19.1 and `outProb` takes the advice state as an argument, here always `vac`.

### "given the solver as a circuit"
The algorithm receives the description `encCircuit C` on its input.  It can therefore run `C`
gate by gate on fresh qubits (independent runs), build larger circuits containing `C`, drop the
measurements (`removeMeas`, the `D°` of the paper) and apply the inverse (the gate set contains the
inverse of each gate): the coherent calls of Definition 19.1 are available to it and each gate
costs a step.  `IsUnitaryImplementation` states Definition 19.1; the claim does not need it.

### Circuits
Qubits, gates, measurements of single qubits; size = qubits + gates + measurements; registers are
lists of distinct qubits; "used only as a control" for a gate of an arbitrary gate set is read as:
the gate matrix is block diagonal in that qubit.  I also forbid measuring an input qubit or
measuring a qubit twice ("only as a control" read strictly); a circuit can always avoid both, so
this does not change which solvers exist.  Semantics are by actual branching on measurement
outcomes; the output register is measured at the end, those measurements are not in the size.
A gate op that is malformed does nothing, but `WellFormed` excludes malformed ops anyway.

### Algorithm model
A finite program (list of instructions) fixed before the input; classical memory: stacks of bits;
quantum memory: qubits `0, 1, 2, …` all in `|0⟩`.  Instructions: push, pop-and-branch, apply a gate
of the gate set, measure-and-branch; each is one step, as in the paper.  Departures, all within a
polynomial factor of time: (i) a qubit is addressed by the height of a stack (unary), so moving an
address costs steps, where the paper counts only gates; (ii) qubits are not "prepared": every
never-touched qubit is fresh, and a run that uses `t` steps touches at most `(max arity) t` qubits;
(iii) random bits ("the algorithms use uniform random bits") are obtained with a Hadamard gate and
a measurement of a fresh qubit, exactly uniform; (iv) input on stack 0, output on stack 1.
Stack machines with two or more stacks simulate Turing machines with linear overhead, so the model
is not too weak; all operations are physical, so it is not too strong.  The program may contain
constants depending on the gate set (it is chosen after it).

### Probability and time
"with probability at least 1 − 2^{-n}": for each fixed input, over the run of the algorithm
(measurement outcomes, which include its random bits and the runs of the solver circuit); nothing
is random in the input.  "in time polynomial in …" is read as: every run of nonzero probability has
halted within `p(…)` steps (`HaltsWithin`), and the success event is "halted within that time with
a good output".  The weaker reading (only the successful runs are fast) is implied by this one.
Branches of probability zero are not required to halt (cf. the explicit "including those of
probability zero" in Fact 19.2, absent here).

### Output
`n` vectors of `L` as the columns of a rational `n × n` matrix (vectors of a rational lattice are
rational), encoded by `encMat`.  Definition 1.2's "γ ≥ 1" is not imposed on the factor: for
`γ < 1` the property is unsatisfiable (take `x` a shortest nonzero vector), so a small `K` cannot
make the claim easier.

### Gate-set hypotheses
`GateSetOK` transcribes Section 19.1.  Universality: `k ≥ 2` fixed, every `U ∈ U(2^k)`, every
`ε > 0`, a word of gates placed on qubits `< k` and a phase `c` with all entries within `ε`
(entrywise instead of operator norm: same limits in finite dimension).  Computability of entries is
stated with the same machine model, by a classical program, time polynomial in `j`; the output is
a pair of rationals.  Without this hypothesis the claim would be asserted for gate sets with
uncomputable entries, which the paper does not intend.

### Which honest object satisfies each hypothesis
* `GateSetOK G`: `G = [H, NOT, CNOT, Toffoli, T, T†]` (H, NOT, CNOT, Toffoli are self-inverse; H, T,
  CNOT generate a dense subgroup of U(4) up to phase; entries are 0, ±1, ±1/√2, e^{±iπ/4}).
* `Hyp n m γ′`: `n = 2, m = 50, γ′ = 1`: `(7·50^{3/2})^{2/50} ≈ 1.367 ≤ 0.2·√50 ≈ 1.414`, `1 ≤ 1.1^50`.
* `SolvesGapSVP G C (m+1) γ′ b`: the function "is `λ₁(L) ≤ d`" on the finitely many bit strings of
  length `≤ b` that encode instances is a Boolean function of `b` bits (after padding; the encoding
  is self-delimiting, so padding is harmless); every Boolean function is computed exactly by a
  reversible circuit of NOT, CNOT and Toffoli gates with ancillas, with the input qubits only as
  controls and one output qubit, no measurements.  It answers correctly with probability 1.
* `B.det ≠ 0`: the identity matrix.

### Junk values
* `Real.logb 2 m`: `m ≥ 50` under `Hyp`, so positive; `Real.logb 2 n` with `n ≥ 2` is `≥ 1`.
  Both square roots have nonnegative arguments.  (`log = log₂`, Section 2.1.)
* `rpow`: the base `7 γ′ m^{3/2}` is `> 0`; the exponent `n/m` has `m ≥ 50`, no division by zero;
  `n^c` has base `≥ 2`.  `1.1^m`, `(1/2)^n` are natural powers.
* `sInf` in `succMin`/`lam1`: used for nonsingular `B` of size `N = m + 1 ≥ 51`; the set is nonempty
  (some lattice vector is nonzero) and bounded below by 0 (for `r < 0` the span is `⊥`), and the
  infimum is the usual `λ₁ > 0`.  For singular `B` or `N = 0` it would be junk, but such `B` are
  excluded from instances (`B.det ≠ 0`) and `N ≥ 51`.
* No `ℕ` subtraction and no `ℚ`/`ℝ` division by a variable other than `n/m` above; the probability
  bound `1 - (1/2)^n` is real.
* `List.getD … 0`, `G[g]?`, `P[pc]?`: defaults are guarded by the length/`Nodup` test in
  `applyGateIdx` (otherwise the op is the identity, which costs a step and gives nothing), and an
  out-of-range program counter is the definition of halting.
* `List.zip` in `inputSet` truncates: explained above (padding / prefix).
* `Finsupp.mapDomain` in `initState` could merge basis states if advice qubits met the input
  register; `CircuitWithAdvice.Valid` excludes it, and in the corollary the advice is `vac`.
* `probOutput` sums weights of branches; total weight is 1 because gates are unitary on distinct
  qubits (`GateSetOK`) and projections split the weight, so it is a probability.
-/

end ReaderLat2D
