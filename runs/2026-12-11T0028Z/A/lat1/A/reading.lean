import Mathlib

/-
Blind reading A of "Galactic quasi-polynomial quantum algorithms for integral and module
lattices" (Anthropic, November 2026), Part 1 headline claims:
Theorem 1.1, Theorem 1.4(a)(b)(c)(d), Corollary 1.5.

Everything below is built from scratch (Mathlib has no quantum algorithm model and no discrete
Gaussians).  See the long comment block at the end of the file for every ambiguity and choice.
-/

namespace ReaderLat1A

noncomputable section

open Matrix
open scoped ENNReal BigOperators

attribute [local instance 0] Classical.propDecidable

/-! ## 1.  Quantum circuits (Definition A.8) -/

/-- The gates of Definition A.8: NOT, Hadamard, controlled Hadamard, controlled NOT, Toffoli,
and `diag(1,1,1,e^{2πi/16})` together with its inverse (the set is closed under inverses; all
the other gates listed are involutions).  Wires are natural numbers. -/
inductive Gate where
  | NOT (a : ℕ)
  | H (a : ℕ)
  | CH (c a : ℕ)
  | CNOT (c a : ℕ)
  | TOF (c d a : ℕ)
  | PH (c a : ℕ) (inverse : Bool)
  deriving DecidableEq, Inhabited

/-- The wires an elementary gate acts on. -/
def Gate.wires : Gate → List ℕ
  | .NOT a => [a]
  | .H a => [a]
  | .CH c a => [c, a]
  | .CNOT c a => [c, a]
  | .TOF c d a => [c, d, a]
  | .PH c a _ => [c, a]

/-- A gate is well formed on `n` qubits if its wires are pairwise distinct and `< n`. -/
def Gate.ok (n : ℕ) (g : Gate) : Bool :=
  g.wires.all (fun a => decide (a < n)) && decide g.wires.Nodup

/-- An elementary operation of a circuit: a gate, or a measurement of a single qubit in the
computational basis. -/
inductive Elem where
  | gate (g : Gate)
  | meas (a : ℕ)
  deriving DecidableEq, Inhabited

/-- A circuit is a finite sequence of elementary operations.  Its `size` is `List.length`. -/
abbrev Circuit := List Elem

/-- A (not necessarily normalised) state of `n` qubits: amplitudes indexed by bit strings. -/
abbrev QState (n : ℕ) := (Fin n → Bool) → ℂ

/-- Read wire `a` of a basis state (out-of-range wires read `false`). -/
def bitAt {n : ℕ} (x : Fin n → Bool) (a : ℕ) : Bool := if h : a < n then x ⟨a, h⟩ else false

/-- Write wire `a` of a basis state (out-of-range writes are ignored). -/
def updAt {n : ℕ} (x : Fin n → Bool) (a : ℕ) (v : Bool) : Fin n → Bool :=
  fun i => if (i : ℕ) = a then v else x i

/-- Flip wire `a` of a basis state. -/
def flipAt {n : ℕ} (x : Fin n → Bool) (a : ℕ) : Fin n → Bool := updAt x a (!bitAt x a)

/-- The phase `e^{2πi/16}`. -/
def omega16 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 16)

/-- The unitary action of a gate on `n` qubits.  A gate that is not well formed on `n` qubits
acts as the identity, so that every gate of the model is a unitary. -/
def applyGate {n : ℕ} (g : Gate) (ψ : QState n) : QState n :=
  if ¬ Gate.ok n g then ψ else
  match g with
  | .NOT a => fun x => ψ (flipAt x a)
  | .H a => fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ (updAt x a false) + (if bitAt x a then -1 else 1) * ψ (updAt x a true))
  | .CH c a => fun x =>
      if bitAt x c then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ (updAt x a false) + (if bitAt x a then -1 else 1) * ψ (updAt x a true))
      else ψ x
  | .CNOT c a => fun x => if bitAt x c then ψ (flipAt x a) else ψ x
  | .TOF c d a => fun x => if bitAt x c && bitAt x d then ψ (flipAt x a) else ψ x
  | .PH c a inv => fun x =>
      if bitAt x c && bitAt x a then (if inv then omega16⁻¹ else omega16) * ψ x else ψ x

/-- The unnormalised state after a measurement of wire `a` with outcome `o`. -/
def collapse {n : ℕ} (a : ℕ) (o : Bool) (ψ : QState n) : QState n :=
  fun x => if bitAt x a = o then ψ x else 0

/-- The squared norm of a state; for a branch of a measurement sequence this is the probability
of that branch. -/
def sqNorm {n : ℕ} (ψ : QState n) : ℝ := ∑ x : Fin n → Bool, Complex.normSq (ψ x)

/-- The unnormalised state at the end of the circuit on the branch in which the measurements
gave the outcomes `os` (and `0` if `os` does not have one entry per measurement). -/
def runOut {n : ℕ} : Circuit → QState n → List Bool → QState n
  | [], ψ, [] => ψ
  | [], _, _ :: _ => 0
  | (.gate g) :: C, ψ, os => runOut C (applyGate g ψ) os
  | (.meas a) :: C, ψ, o :: os => runOut C (collapse a o ψ) os
  | (.meas _) :: _, _, [] => 0

/-- The number of measurements of a circuit. -/
def numMeas (C : Circuit) : ℕ :=
  C.countP (fun e => match e with | .meas _ => true | .gate _ => false)

/-- The probability that the measurements of `C`, started in the state `ψ`, give `os`. -/
def outcomeProb {n : ℕ} (C : Circuit) (ψ : QState n) (os : List Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (sqNorm (runOut C ψ os))

/-- The state `|0…0⟩`: all qubits of a freshly prepared circuit start in `|0⟩`. -/
def zeroState (n : ℕ) : QState n := fun x => if x = (fun _ => false) then 1 else 0

/-! ## 2.  The algorithm model (Definition A.8):
a classical randomised bit-RAM that builds circuits and executes them on fresh qubits. -/

/-- The gate kinds that the machine can emit; the wires are taken from the wire registers. -/
inductive GateKind where
  | kNOT | kH | kCH | kCNOT | kTOF | kPH | kPHinv
  deriving DecidableEq, Inhabited

/-- Build a gate of the given kind from the wire registers. -/
def mkGate (k : GateKind) (w : ℕ → ℕ) : Gate :=
  match k with
  | .kNOT => .NOT (w 0)
  | .kH => .H (w 0)
  | .kCH => .CH (w 0) (w 1)
  | .kCNOT => .CNOT (w 0) (w 1)
  | .kTOF => .TOF (w 0) (w 1) (w 2)
  | .kPH => .PH (w 0) (w 1) false
  | .kPHinv => .PH (w 0) (w 1) true

/-- The instructions of the machine.  Each is one bit operation (one step), except `exec`,
which in addition is charged the number of elementary operations of the circuit it runs. -/
inductive Instr where
  /-- `acc := mem addr` -/
  | load
  /-- `mem addr := acc` -/
  | store
  /-- `acc := !acc` -/
  | notAcc
  /-- `acc := acc && mem addr` -/
  | andMem
  /-- `addr := 0` -/
  | clearAddr
  /-- `addr := 2 * addr + acc` -/
  | shiftAddr
  /-- `acc := addr % 2 = 1; addr := addr / 2` -/
  | dropAddr
  /-- `wreg i := addr` -/
  | setWire (i : ℕ)
  /-- `nq := addr` (the number of qubits of the next circuit) -/
  | setNQ
  /-- append a gate of this kind, on the wires in the wire registers, to the circuit -/
  | emit (k : GateKind)
  /-- append a measurement of the wire in `wreg 0` to the circuit -/
  | emitMeas
  /-- execute the circuit built so far on `nq` fresh qubits, write the measurement outcomes
  into memory at `addr, addr+1, …`, and empty the circuit buffer -/
  | exec
  /-- `acc := a fresh random bit` -/
  | rand
  /-- append `acc` to the output -/
  | outBit
  /-- `pc := j` -/
  | jump (j : ℕ)
  /-- `if acc then pc := j` -/
  | branch (j : ℕ)
  /-- stop -/
  | halt
  deriving DecidableEq, Inhabited

/-- A program: the algorithm itself (a finite list of instructions). -/
abbrev Program := List Instr

/-- A configuration of the machine.  `steps` counts bit operations and elementary operations of
circuits, `maxq` is the largest number of qubits of a circuit executed so far. -/
structure Config where
  pc : ℕ
  acc : Bool
  addr : ℕ
  mem : ℕ → Bool
  wreg : ℕ → ℕ
  nq : ℕ
  buf : Circuit
  out : List Bool
  steps : ℕ
  maxq : ℕ

/-- The instruction the machine is about to execute; past the end of the program it halts. -/
def instrAt (A : Program) (c : Config) : Instr := (A[c.pc]?).getD Instr.halt

/-- The machine has halted. -/
def IsHalted (A : Program) (c : Config) : Prop := instrAt A c = Instr.halt

/-- The successor configuration of a deterministic instruction. -/
def detStep (i : Instr) (c : Config) : Config :=
  match i with
  | .load => { c with acc := c.mem c.addr, pc := c.pc + 1, steps := c.steps + 1 }
  | .store => { c with mem := Function.update c.mem c.addr c.acc, pc := c.pc + 1,
                       steps := c.steps + 1 }
  | .notAcc => { c with acc := !c.acc, pc := c.pc + 1, steps := c.steps + 1 }
  | .andMem => { c with acc := c.acc && c.mem c.addr, pc := c.pc + 1, steps := c.steps + 1 }
  | .clearAddr => { c with addr := 0, pc := c.pc + 1, steps := c.steps + 1 }
  | .shiftAddr => { c with addr := 2 * c.addr + (if c.acc then 1 else 0), pc := c.pc + 1,
                           steps := c.steps + 1 }
  | .dropAddr => { c with acc := decide (c.addr % 2 = 1), addr := c.addr / 2, pc := c.pc + 1,
                          steps := c.steps + 1 }
  | .setWire i => { c with wreg := Function.update c.wreg i c.addr, pc := c.pc + 1,
                           steps := c.steps + 1 }
  | .setNQ => { c with nq := c.addr, pc := c.pc + 1, steps := c.steps + 1 }
  | .emit k => { c with buf := c.buf ++ [.gate (mkGate k c.wreg)], pc := c.pc + 1,
                        steps := c.steps + 1 }
  | .emitMeas => { c with buf := c.buf ++ [.meas (c.wreg 0)], pc := c.pc + 1,
                          steps := c.steps + 1 }
  | .outBit => { c with out := c.out ++ [c.acc], pc := c.pc + 1, steps := c.steps + 1 }
  | .jump j => { c with pc := j, steps := c.steps + 1 }
  | .branch j => { c with pc := if c.acc then j else c.pc + 1, steps := c.steps + 1 }
  | .rand => c
  | .exec => c
  | .halt => c

/-- The successor configuration of `rand` when the fresh random bit is `b`. -/
def randStep (b : Bool) (c : Config) : Config :=
  { c with acc := b, pc := c.pc + 1, steps := c.steps + 1 }

/-- The successor configuration of `exec` when the measurements give the outcomes `os`. -/
def execStep (c : Config) (os : List Bool) : Config :=
  { c with
    mem := fun a => if c.addr ≤ a ∧ a - c.addr < os.length then os.getD (a - c.addr) false
                    else c.mem a
    buf := []
    pc := c.pc + 1
    steps := c.steps + 1 + c.buf.length
    maxq := max c.maxq c.nq }

/-- One step of the machine, as a (sub)probability kernel on configurations.  A halted
configuration is absorbing and its step counter is frozen. -/
def kernel (A : Program) (c c' : Config) : ℝ≥0∞ :=
  match instrAt A c with
  | .halt => if c' = c then 1 else 0
  | .rand =>
      (if c' = randStep false c then 1 else 0) / 2 + (if c' = randStep true c then 1 else 0) / 2
  | .exec =>
      ∑' os : List Bool,
        if os.length = numMeas c.buf ∧ c' = execStep c os then
          outcomeProb c.buf (zeroState c.nq) os else 0
  | i => if c' = detStep i c then 1 else 0

/-- The distribution after `n` steps. -/
def iter (A : Program) : ℕ → Config → Config → ℝ≥0∞
  | 0, c, c' => if c' = c then 1 else 0
  | n + 1, c, c' => ∑' d : Config, iter A n c d * kernel A d c'

/-- A configuration occurs with positive probability in the run started at `c₀`. -/
def Reachable (A : Program) (c₀ c : Config) : Prop := ∃ n, iter A n c₀ c ≠ 0

/-- The distribution of the halting configuration (halted configurations are absorbing, so the
probabilities increase with the number of steps). -/
def haltDist (A : Program) (c₀ c : Config) : ℝ≥0∞ :=
  if IsHalted A c then ⨆ n, iter A n c₀ c else 0

/-- The probability that the run started at `c₀` terminates. -/
def haltProb (A : Program) (c₀ : Config) : ℝ≥0∞ := ∑' c : Config, haltDist A c₀ c

/-- The expected number of steps: infinite if the algorithm does not terminate almost surely. -/
def expSteps (A : Program) (c₀ : Config) : ℝ≥0∞ :=
  (∑' c : Config, haltDist A c₀ c * (c.steps : ℝ≥0∞)) + (1 - haltProb A c₀) * ⊤

/-- The probability that the output is the bit string `s`. -/
def outProb (A : Program) (c₀ : Config) (s : List Bool) : ℝ≥0∞ :=
  ∑' c : Config, if c.out = s then haltDist A c₀ c else 0

/-- `A` started at `c₀` is a Las Vegas algorithm with correctness predicate `Good`:
it terminates with probability one and its output is always correct. -/
def LasVegas (A : Program) (c₀ : Config) (Good : List Bool → Prop) : Prop :=
  haltProb A c₀ = 1 ∧ ∀ c, IsHalted A c → haltDist A c₀ c ≠ 0 → Good c.out

/-- Every output that occurs satisfies `Good`. -/
def AlwaysOutput (A : Program) (c₀ : Config) (Good : List Bool → Prop) : Prop :=
  ∀ c, IsHalted A c → haltDist A c₀ c ≠ 0 → Good c.out

/-- `A` started at `c₀` halts, and uses at most `T` steps on every branch. -/
def WorstCaseSteps (A : Program) (c₀ : Config) (T : ℝ) : Prop :=
  haltProb A c₀ = 1 ∧ ∀ c, Reachable A c₀ c → (c.steps : ℝ) ≤ T

/-- Every circuit the run executes has at most `T` qubits. -/
def QubitBound (A : Program) (c₀ : Config) (T : ℝ) : Prop :=
  ∀ c, Reachable A c₀ c → (c.maxq : ℝ) ≤ T

/-- The initial configuration on the input bit string `inp`, which is placed in memory from
address `0` on. -/
def initConfig (inp : List Bool) : Config where
  pc := 0
  acc := false
  addr := 0
  mem := fun a => inp.getD a false
  wreg := fun _ => 0
  nq := 0
  buf := []
  out := []
  steps := 0
  maxq := 0

/-! ## 3.  Encoding of inputs and outputs (Appendix A.1: all numbers are rational,
lattices are given by Gram matrices of bases, vectors by coordinates) -/

/-- A self-delimiting encoding of a bit string. -/
def encBits (l : List Bool) : List Bool := List.replicate l.length true ++ (false :: l)

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool := encBits n.bits

/-- Self-delimiting encoding of an integer: sign bit and absolute value. -/
def encInt (z : ℤ) : List Bool := decide (0 ≤ z) :: encNat z.natAbs

/-- Self-delimiting encoding of a rational number: numerator and denominator. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- Encoding of a rational vector by its coordinates. -/
def encVQ {m : ℕ} (x : Fin m → ℚ) : List Bool := (List.ofFn fun i => encRat (x i)).flatten

/-- Encoding of an integral vector by its coordinates. -/
def encVZ {m : ℕ} (v : Fin m → ℤ) : List Bool := (List.ofFn fun i => encInt (v i)).flatten

/-- Encoding of a rational matrix, row by row. -/
def encMQ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) : List Bool :=
  (List.ofFn fun i => encVQ (M i)).flatten

/-- Encoding of an integral matrix, row by row. -/
def encMZ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : List Bool :=
  (List.ofFn fun i => encVZ (M i)).flatten

/-- Encoding of a family of `m` rational vectors (a full-rank set). -/
def encFam {m : ℕ} (χ : Fin m → (Fin m → ℚ)) : List Bool :=
  (List.ofFn fun i => encVQ (χ i)).flatten

/-- Encoding of a list of sublattices, each given by a list of integral coordinate vectors
(Appendix A.1: other lattices in the same space are given by bases). -/
def encLL {m : ℕ} (L : List (List (Fin m → ℤ))) : List Bool :=
  encNat L.length ++ (L.map (fun vs => encNat vs.length ++ (vs.map encVZ).flatten)).flatten

/-- The output string `'none'`.  All encodings of lattice points below are prefixed by `true`,
so they are different from this string. -/
def noneString : List Bool := [false]

/-! ## 4.  Lattices, forms, duals, summands (Definition 1.2) -/

/-- The symmetric bilinear form with Gram matrix `G` on coordinate vectors over `ℚ`. -/
def bil {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * G i j * y j

/-- The same form on `Λ_ℝ`. -/
def bilR {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * G i j * y j

/-- The rational Gram matrix of an integral one. -/
def Gq {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((G i j : ℤ) : ℚ)

/-- A rational matrix as a real one. -/
def toR {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ((M i j : ℚ) : ℝ)

/-- A rational vector as a real one (`Λ_ℚ ⊆ Λ_ℝ`). -/
def qv {m : ℕ} (x : Fin m → ℚ) : Fin m → ℝ := fun i => ((x i : ℚ) : ℝ)

/-- An integral vector as a rational one (`Λ ⊆ Λ_ℚ`). -/
def zq {m : ℕ} (v : Fin m → ℤ) : Fin m → ℚ := fun i => ((v i : ℤ) : ℚ)

/-- The norm `‖y‖ = b(y,y)^{1/2}` of Definition 1.2. -/
def nrm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (x : Fin m → ℚ) : ℝ :=
  Real.sqrt ((bil G x x : ℚ) : ℝ)

/-- `b` is a positive definite symmetric form on `Λ_ℚ = ℚ^m`. -/
def IsPosDefQ {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  (∀ i j, G i j = G j i) ∧ ∀ x : Fin m → ℚ, x ≠ 0 → 0 < bil G x x

/-- The inclusion `ℤ^m → ℚ^m` of coordinate vectors. -/
def zqHom (m : ℕ) : (Fin m → ℤ) →+ (Fin m → ℚ) where
  toFun v := zq v
  map_zero' := by funext i; simp [zq]
  map_add' a b := by funext i; simp [zq]

/-- The lattice `Λ` itself, in coordinates: the subgroup `ℤ^m` of `Λ_ℚ = ℚ^m` generated by the
given basis. -/
def latSub (m : ℕ) : AddSubgroup (Fin m → ℚ) := (zqHom m).range

/-- The dual `Λ^♯ = {y ∈ Λ_ℚ : b(y,Λ) ⊆ ℤ}` (Definition 1.2). -/
def dualSet {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) : Set (Fin m → ℚ) :=
  {y | ∀ x ∈ latSub m, ∃ z : ℤ, bil G y x = (z : ℚ)}

/-- `P` is an orthogonal summand of the lattice `L`:  `L = P ⊥ (L ∩ P^⊥)` (Definition 1.2). -/
def orthSummand {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ)
    (L P : AddSubgroup (Fin m → ℚ)) : Prop :=
  P ≤ L ∧ ∀ x ∈ L, ∃ p ∈ P, ∃ q ∈ L, (∀ u ∈ P, bil G q u = 0) ∧ x = p + q

/-- The dual of the lattice `P` inside its own rational span. -/
def dualIn {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (P : AddSubgroup (Fin m → ℚ)) :
    Set (Fin m → ℚ) :=
  {y | y ∈ Submodule.span ℚ (P : Set (Fin m → ℚ)) ∧ ∀ u ∈ P, ∃ z : ℤ, bil G y u = (z : ℚ)}

/-- `P` is unimodular: `P = P^♯` (Definition 1.2). -/
def IsUnimodularLat {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (P : AddSubgroup (Fin m → ℚ)) :
    Prop := dualIn G P = (P : Set (Fin m → ℚ))

/-- `P ≠ 0` is indecomposable: its only orthogonal summands are `0` and `P`
(Definition 1.2). -/
def IsIndecomposable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (P : AddSubgroup (Fin m → ℚ)) :
    Prop :=
  P ≠ ⊥ ∧ ∀ Q : AddSubgroup (Fin m → ℚ), orthSummand G P Q → Q = ⊥ ∨ Q = P

/-- The subgroup generated by a finite list of integral coordinate vectors. -/
def spanOf {m : ℕ} (vs : List (Fin m → ℤ)) : AddSubgroup (Fin m → ℚ) :=
  AddSubgroup.closure {x | ∃ v ∈ vs, x = zq v}

/-- A full-rank set in `S`: `m = dim Λ_ℚ` linearly independent vectors of `S`
(Definition 1.2). -/
def IsFullRankIn {m : ℕ} (S : Set (Fin m → ℚ)) (χ : Fin m → (Fin m → ℚ)) : Prop :=
  (∀ i, χ i ∈ S) ∧ LinearIndependent ℚ χ

/-- The norm of a full-rank set: the largest norm of its members (Definition 1.2). -/
def famNorm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (χ : Fin m → (Fin m → ℚ)) : ℝ :=
  ⨆ i, nrm G (χ i)

/-- The `i`-th basis vector of `Λ`. -/
def eVec (m : ℕ) (i : Fin m) : Fin m → ℚ := fun j => if j = i then 1 else 0

/-- The integers `b(y, e_i)` that represent a dual vector `y` in Corollary 1.5(b). -/
def dualCoords {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (y : Fin m → ℚ) : Fin m → ℤ :=
  fun i => (bil G y (eVec m i)).num

/-! ## 5.  Discrete Gaussians (Definition 1.3), statistical distance, condition (Width) -/

/-- `Σ` is a positive definite operator on `Λ_ℝ` that is symmetric with respect to `b`
(Theorem 1.4(c)); it is given by a rational matrix. -/
def IsSigma {m : ℕ} (G S : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  (∀ x y : Fin m → ℝ, bilR (toR G) ((toR S) *ᵥ x) y = bilR (toR G) x ((toR S) *ᵥ y)) ∧
  (∀ x : Fin m → ℝ, x ≠ 0 → 0 < bilR (toR G) x ((toR S) *ᵥ x))

/-- The largest eigenvalue `‖A‖` of a symmetric operator `A ≥ 0` (the convention fixed just
before Theorem 1.4). -/
def maxEig {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v}

/-- Condition (Width): `(Tr Σ⁻¹)^{1/2} + (4 ln(8/ε) ‖Σ⁻¹‖)^{1/2} ≤ (2π)^{1/2}`. -/
def WidthCond {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) : Prop :=
  Real.sqrt (Matrix.trace ((toR S)⁻¹)) +
      Real.sqrt (4 * Real.log (8 / (ε : ℝ)) * maxEig ((toR S)⁻¹)) ≤ Real.sqrt (2 * Real.pi)

/-- The unnormalised Gaussian weight `exp(-π b(y - c, Σ⁻¹ (y - c)))` of Definition 1.3. -/
def gWeight {m : ℕ} (G S : Matrix (Fin m) (Fin m) ℚ) (c y : Fin m → ℚ) : ℝ :=
  Real.exp (-Real.pi * bilR (toR G) (qv y - qv c) ((toR S)⁻¹ *ᵥ (qv y - qv c)))

/-- The total Gaussian mass of `Λ^♯`. -/
def gMass {m : ℕ} (G S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) : ℝ≥0∞ :=
  ∑' y : Fin m → ℚ, if y ∈ dualSet G then ENNReal.ofReal (gWeight G S c y) else 0

/-- The discrete Gaussian `D_{Λ^♯,√Σ,c}` of Definition 1.3, as a distribution on `Λ_ℚ`
supported on `Λ^♯`. -/
def discGauss {m : ℕ} (G S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (y : Fin m → ℚ) :
    ℝ≥0∞ :=
  if y ∈ dualSet G then ENNReal.ofReal (gWeight G S c y) / gMass G S c else 0

/-- The statistical distance of two distributions on a countable set. -/
def statDist {α : Type*} (p q : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' a : α, ((p a - q a) + (q a - p a))) / 2

/-! ## 6.  The function `T(m, β)` of equation (1.1) -/

/-- `T(m, β) = m^{4 log m + 4 log log 4m} β^{C_T}`, with `log = log₂`.  The constant `C_T` is a
parameter here; in each statement below it is quantified once, outside everything else. -/
def TT (CT : ℝ) (m β : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * Real.logb 2 m + 4 * Real.logb 2 (Real.logb 2 (4 * m))) * (β : ℝ) ^ CT

/-! ## 7.  Inputs of the algorithms -/

/-- Input of Theorem 1.1 and of Theorem 1.4(a) and Corollary 1.5(a): the Gram matrix. -/
def inpGram {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : List Bool := encNat m ++ encMZ G

/-- Input of Theorem 1.4(b): Gram matrix, full-rank set, target, `ε`. -/
def inpB {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ))
    (t : Fin m → ℚ) (ε : ℚ) : List Bool :=
  encNat m ++ encMZ G ++ encFam χ ++ encVQ t ++ encRat ε

/-- Input of Theorem 1.4(c): Gram matrix, full-rank set, `Σ`, `c`, `ε`. -/
def inpC {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ))
    (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (ε : ℚ) : List Bool :=
  encNat m ++ encMZ G ++ encFam χ ++ encMQ S ++ encVQ c ++ encRat ε

/-- Input of Theorem 1.4(d): Gram matrix, full-rank set, `ε`. -/
def inpD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ)) (ε : ℚ) :
    List Bool :=
  encNat m ++ encMZ G ++ encFam χ ++ encRat ε

/-- The data of Corollary 1.5(b) whose total bit length is bounded by `β`. -/
def inpCor {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ)
    (c : Fin m → ℚ) (ε : ℚ) : List Bool :=
  encNat m ++ encMZ G ++ encMQ S ++ encVQ c ++ encRat ε

/-- Input of the algorithm `A₁` of Corollary 1.5(b): that data together with the advice. -/
def inpCorAdv {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ)
    (c : Fin m → ℚ) (ε : ℚ) (χ : List Bool) : List Bool :=
  inpCor G S c ε ++ encBits χ

/-! ## 8.  The six claims -/

/-- **Theorem 1.1** (Rotations of `ℤ^m`).  There is a Las Vegas quantum algorithm that, given
the Gram matrix `G ∈ ℤ^{m×m}`, of at most `β` bits, of a basis of a lattice isometric to `ℤ^m`,
computes a matrix `U ∈ GL_m(ℤ)` such that `UᵀGU` is the identity matrix.  Its expected number of
steps and its number of qubits are at most `T(m, β)`. -/
theorem reading_thm_1_1 :
    ∃ CT : ℝ, 0 < CT ∧ ∃ A : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (β : ℕ),
        1 ≤ m → 2 ≤ β → (inpGram G).length ≤ β →
        (∃ U : Matrix (Fin m) (Fin m) ℤ, IsUnit U.det ∧ Uᵀ * G * U = 1) →
        LasVegas A (initConfig (inpGram G))
            (fun s => ∃ U : Matrix (Fin m) (Fin m) ℤ,
              IsUnit U.det ∧ Uᵀ * G * U = 1 ∧ s = encMZ U) ∧
          expSteps A (initConfig (inpGram G)) ≤ ENNReal.ofReal (TT CT m β) ∧
          QubitBound A (initConfig (inpGram G)) (TT CT m β) := by
  sorry

/-- **Theorem 1.4(a)** (Short dual vectors).  For a positive definite integral form `b` on a
lattice `Λ` of rank `m ≥ 1`, given by its Gram matrix on a basis, there is a Las Vegas quantum
algorithm that computes a full-rank set in `Λ^♯` of norm at most `12 m`.  Its expected number of
steps and its number of qubits are at most `T = T(m, β)`. -/
theorem reading_thm_1_4a :
    ∃ CT : ℝ, 0 < CT ∧ ∃ A : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (β : ℕ),
        1 ≤ m → 2 ≤ β → IsPosDefQ (Gq G) → (inpGram G).length ≤ β →
        LasVegas A (initConfig (inpGram G))
            (fun s => ∃ ξ : Fin m → (Fin m → ℚ),
              IsFullRankIn (dualSet (Gq G)) ξ ∧ famNorm (Gq G) ξ ≤ 12 * m ∧ s = encFam ξ) ∧
          expSteps A (initConfig (inpGram G)) ≤ ENNReal.ofReal (TT CT m β) ∧
          QubitBound A (initConfig (inpGram G)) (TT CT m β) := by
  sorry

/-- **Theorem 1.4(b)** (Decoding up to distance `1/2`).  There is a quantum algorithm that,
given `t ∈ Λ_ℚ` and `ε`, returns, in at most `T` steps, a point `v ∈ Λ` with `‖v - t‖ < 1/2` or
'none'.  If such a point exists, it is unique, and it is returned with probability at least
`1 - ε`.  (The input also contains the Gram matrix and a full-rank set `(χ_i)` in `Λ^♯` of norm
at most `12 m`.) -/
theorem reading_thm_1_4b :
    ∃ CT : ℝ, 0 < CT ∧ ∃ A : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ)) (t : Fin m → ℚ)
        (ε : ℚ) (β : ℕ),
        1 ≤ m → 2 ≤ β → IsPosDefQ (Gq G) → 0 < ε → ε ≤ 1 / 2 →
        IsFullRankIn (dualSet (Gq G)) χ → famNorm (Gq G) χ ≤ 12 * m →
        (inpB G χ t ε).length ≤ β →
        WorstCaseSteps A (initConfig (inpB G χ t ε)) (TT CT m β) ∧
          AlwaysOutput A (initConfig (inpB G χ t ε))
            (fun s => s = noneString ∨ ∃ v : Fin m → ℤ,
              nrm (Gq G) (zq v - t) < 1 / 2 ∧ s = true :: encVZ v) ∧
          ((∃ v : Fin m → ℤ, nrm (Gq G) (zq v - t) < 1 / 2) →
            (∀ v w : Fin m → ℤ, nrm (Gq G) (zq v - t) < 1 / 2 →
                nrm (Gq G) (zq w - t) < 1 / 2 → v = w) ∧
            ∀ v : Fin m → ℤ, nrm (Gq G) (zq v - t) < 1 / 2 →
              1 - ENNReal.ofReal ε ≤
                outProb A (initConfig (inpB G χ t ε)) (true :: encVZ v)) := by
  sorry

/-- **Theorem 1.4(c)** (Gaussian sampling).  Let `Σ` be a positive definite operator on `Λ_ℝ`
that is symmetric with respect to `b` and has a rational matrix, let `c ∈ Λ_ℚ`, and suppose that
(Width) holds.  There is a quantum algorithm that, given `Σ`, `c` and `ε`, returns, in at most
`T` steps and with at most `T` qubits, an element of `Λ^♯` whose distribution is within
statistical distance `ε` of `D_{Λ^♯,√Σ,c}`. -/
theorem reading_thm_1_4c :
    ∃ CT : ℝ, 0 < CT ∧ ∃ A : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ))
        (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (ε : ℚ) (β : ℕ),
        1 ≤ m → 2 ≤ β → IsPosDefQ (Gq G) → 0 < ε → ε ≤ 1 / 2 →
        IsFullRankIn (dualSet (Gq G)) χ → famNorm (Gq G) χ ≤ 12 * m →
        IsSigma (Gq G) S → WidthCond S ε →
        (inpC G χ S c ε).length ≤ β →
        WorstCaseSteps A (initConfig (inpC G χ S c ε)) (TT CT m β) ∧
          QubitBound A (initConfig (inpC G χ S c ε)) (TT CT m β) ∧
          AlwaysOutput A (initConfig (inpC G χ S c ε))
            (fun s => ∃ y ∈ dualSet (Gq G), s = encVQ y) ∧
          statDist
            (fun y : Fin m → ℚ =>
              if y ∈ dualSet (Gq G) then outProb A (initConfig (inpC G χ S c ε)) (encVQ y)
              else 0)
            (discGauss (Gq G) S c) ≤ ENNReal.ofReal ε := by
  sorry

/-- **Theorem 1.4(d)** (Unimodular summands).  There is a quantum algorithm that, given `ε`,
returns, in at most `T` steps and with at most `T` qubits, a list of pairwise orthogonal
unimodular summands of `Λ`.  With probability at least `1 - ε` the list consists of all
indecomposable unimodular summands of `Λ`. -/
theorem reading_thm_1_4d :
    ∃ CT : ℝ, 0 < CT ∧ ∃ A : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → (Fin m → ℚ)) (ε : ℚ) (β : ℕ),
        1 ≤ m → 2 ≤ β → IsPosDefQ (Gq G) → 0 < ε → ε ≤ 1 / 2 →
        IsFullRankIn (dualSet (Gq G)) χ → famNorm (Gq G) χ ≤ 12 * m →
        (inpD G χ ε).length ≤ β →
        WorstCaseSteps A (initConfig (inpD G χ ε)) (TT CT m β) ∧
          QubitBound A (initConfig (inpD G χ ε)) (TT CT m β) ∧
          AlwaysOutput A (initConfig (inpD G χ ε))
            (fun s => ∃ L : List (List (Fin m → ℤ)), s = encLL L ∧
              (∀ vs ∈ L, orthSummand (Gq G) (latSub m) (spanOf vs) ∧
                IsUnimodularLat (Gq G) (spanOf vs)) ∧
              L.Pairwise (fun vs ws => ∀ u ∈ spanOf vs, ∀ w ∈ spanOf ws,
                bil (Gq G) u w = 0)) ∧
          1 - ENNReal.ofReal ε ≤
            ∑' L : List (List (Fin m → ℤ)),
              (if {P : AddSubgroup (Fin m → ℚ) | ∃ vs ∈ L, P = spanOf vs} =
                  {P : AddSubgroup (Fin m → ℚ) | orthSummand (Gq G) (latSub m) P ∧
                    IsUnimodularLat (Gq G) P ∧ IsIndecomposable (Gq G) P} then
                outProb A (initConfig (inpD G χ ε)) (encLL L) else 0) := by
  sorry

/-- **Corollary 1.5** (Gaussian sampler).  There are quantum algorithms `A₀` and `A₁` with the
following properties.  (a) Given the Gram matrix of `b`, of at most `β` bits, `A₀` computes an
advice string `χ` of `poly(β)` bits; the expected number of steps and the number of qubits are
at most `T(m, β)`.  (b) Given the Gram matrix, `Σ`, `c` and `ε`, of at most `β` bits in total,
and the output `χ` of `A₀`, the algorithm `A₁` returns, in at most `T(m, β)` steps and with at
most `T(m, β)` qubits, an element `y` of `Λ^♯`, represented by the integers `b(y, e_i)`, which
have `poly(β)` bits.  Conditionally on `χ` and on all previous executions of `A₁`, the
distribution of `y` is within statistical distance `ε` of `D_{Λ^♯,√Σ,c}`. -/
theorem reading_cor_1_5 :
    ∃ CT : ℝ, 0 < CT ∧ ∃ Cp dp : ℕ, ∃ A₀ A₁ : Program,
      ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ)
        (c : Fin m → ℚ) (ε : ℚ) (β : ℕ),
        1 ≤ m → 2 ≤ β → IsPosDefQ (Gq G) → 0 < ε → ε ≤ 1 / 2 →
        IsSigma (Gq G) S → WidthCond S ε →
        (inpCor G S c ε).length ≤ β →
        -- (a)
        (haltProb A₀ (initConfig (inpGram G)) = 1 ∧
          (∀ cfg, IsHalted A₀ cfg → haltDist A₀ (initConfig (inpGram G)) cfg ≠ 0 →
            cfg.out.length ≤ Cp * β ^ dp) ∧
          expSteps A₀ (initConfig (inpGram G)) ≤ ENNReal.ofReal (TT CT m β) ∧
          QubitBound A₀ (initConfig (inpGram G)) (TT CT m β)) ∧
        -- (b)
        (∀ adv : List Bool, 0 < outProb A₀ (initConfig (inpGram G)) adv →
          WorstCaseSteps A₁ (initConfig (inpCorAdv G S c ε adv)) (TT CT m β) ∧
          QubitBound A₁ (initConfig (inpCorAdv G S c ε adv)) (TT CT m β) ∧
          AlwaysOutput A₁ (initConfig (inpCorAdv G S c ε adv))
            (fun s => (∃ y ∈ dualSet (Gq G), s = encVZ (dualCoords (Gq G) y)) ∧
              s.length ≤ Cp * β ^ dp) ∧
          statDist
            (fun y : Fin m → ℚ =>
              if y ∈ dualSet (Gq G) then
                outProb A₁ (initConfig (inpCorAdv G S c ε adv)) (encVZ (dualCoords (Gq G) y))
              else 0)
            (discGauss (Gq G) S c) ≤ ENNReal.ofReal ε) := by
  sorry

end

/-!
# Comment block: ambiguities, choices, and why the model is neither too strong nor too weak

Everything below concerns how the printed statements were turned into the Lean statements
above.  No claim is proved; `sorry` occurs only in the six claim theorems; all definitions are
complete.

## A. The algorithm model (Definition A.8)

A quantum algorithm is, in the paper, "a classical randomized algorithm on a random access
machine that may construct circuits, execute them on fresh qubits and use the outcomes"; its
*steps* are "its bit operations, including those for the construction of the circuits, and the
elementary operations of these circuits"; its *number of qubits* is "the largest number of
qubits of these circuits".

* **Classical part.**  `Program = List Instr`, run on `Config` (a bit-addressable RAM: an
  accumulator bit `acc`, an address register `addr`, an infinite bit memory `mem : ℕ → Bool`,
  three wire registers `wreg`, a qubit-count register `nq`, a circuit buffer `buf`, an output
  string `out`, and the two counters `steps`, `maxq`).  Indirect addressing is available
  (`clearAddr`, `shiftAddr`, `dropAddr` build and take apart an address bit by bit, `load` and
  `store` use it), so this is a genuine RAM; `rand` supplies the random bits, `branch`/`jump`
  the control flow.  Every instruction costs exactly one step.  There is no free computation:
  the transition function is a fixed finite table (the program), each table entry performs one
  bit operation.  This is the key point against "a step count that ignores bit operations".
* **Quantum part.**  `emit`/`emitMeas` append one elementary operation to the circuit buffer
  (one step each, which is the "bit operations for the construction of the circuits"), and
  `exec` runs the buffered circuit on `nq` fresh qubits in the state `|0…0⟩`, writes the
  measurement outcomes into memory, and is charged `1 + buf.length` steps, i.e. the circuit's
  size, which is its number of elementary operations.  `maxq` records the largest `nq` used.
  Thus both kinds of steps of Definition A.8 are counted, and the qubit count is the maximum
  over the executed circuits, as the paper says.
* **Gate set.**  Definition A.8 fixes *some* finite set of gates with algebraic entries, closed
  under inverses, containing NOT, H, CH, CNOT, Toffoli and `diag(1,1,1,e^{2πi/16})`, and
  universal.  I did not quantify over that set: I took exactly the six listed gates plus the
  inverse of the phase gate (the others are involutions), which is itself a legitimate choice
  of the paper's set (it is finite, closed under inverses, has algebraic entries, and
  H + Toffoli is already universal in the stated sense).  Since this set is contained in every
  set the paper allows, an algorithm in my model is an algorithm in the paper's model: my
  statements are at least as strong as the paper's, never easier.  No "exact arbitrary unitary"
  is available: `applyGate` only implements these seven gates.
* **Degenerate gates.**  A gate whose wires are not pairwise distinct or not `< n` would in
  general not be unitary (e.g. "CNOT with control = target" maps `(ψ₀,ψ₁)` to `(ψ₀,ψ₀)` and can
  *increase* the norm, i.e. manufacture probability).  `Gate.ok` rejects those, and `applyGate`
  then acts as the identity.  So every gate of the model is unitary and total probability is
  never created; this is essential, since "probability at least `1 - ε`" would otherwise be
  trivially satisfiable.
* **Measurements and probabilities.**  `runOut C ψ os` is the *unnormalised* state on the branch
  whose measurement outcomes are `os`; the probability of that branch is the squared norm
  `sqNorm`, which is exactly the Born rule with the usual collapse (this is why no
  normalisation and no division appears anywhere, and why no probability can exceed one).  The
  classical machine receives all measurement outcomes, which is what "use the outcomes" means.
* **Input register.**  Definition A.8 allows a circuit to have an input register containing a
  bit string, used only as a control.  My circuits always start in `|0…0⟩`; a classical bit
  string is loaded by emitting NOT gates (one step per bit).  This is a *restriction* of the
  paper's model (a circuit with an empty input register), hence makes the claims no easier.
* **Excluded strengthenings.**  There is no post-selection (nothing conditions on an outcome:
  `kernel` keeps all branches, with their Born weights), no quantum random access to memory
  (`exec` reads nothing from memory into the quantum state; the only way to inject classical
  data into a circuit is to emit gates, one step per gate, exactly as A.3 demands), no real
  numbers "for free" (all registers are bits and naturals; all numbers in inputs and outputs are
  rational, as Appendix A says), and no infinite gate set.
* **Weakness check.**  The model is a bit-RAM, hence slower than a word-RAM by a factor
  polynomial in the bit length of the quantities handled.  Since `C_T` is existentially
  quantified in each statement and the bound contains the factor `β^{C_T}` with
  `β ≥ |input| ≥ m²`-ish, such polynomial overheads are absorbed by increasing `C_T`; they
  cannot turn a true claim into a false one for reasons the paper does not intend.  Likewise,
  allowing only one bit per instruction does not restrict what can be computed.

### Expectation, worst-case bounds, probabilities

* `kernel` is a Markov kernel on configurations: deterministic instructions give weight 1 to
  their successor, `rand` gives 1/2 to each successor (fresh random bits), and `exec` gives each
  outcome string its Born probability.  `iter A n` is the `n`-step distribution.  Halted
  configurations are absorbing and their step counter is frozen, so `iter A n c₀ c` is
  non-decreasing in `n` for halted `c`, and `haltDist` is its supremum — no limits, no measure
  theory needed.  `haltProb` is the termination probability.
* `expSteps = (∑ over halted configurations) prob · steps + (1 - haltProb)·∞`.  In `ℝ≥0∞`,
  `(1-1)·∞ = 0·∞ = 0`, so the second term vanishes exactly when the algorithm terminates almost
  surely, and is `∞` otherwise.  Hence `expSteps ≤ T` with finite `T` forces termination with
  probability one: this is a genuine expectation over the randomness of the random bits *and*
  of the measurements, not a best case.
* **Las Vegas** (`LasVegas`) is exactly Definition A.8: terminates with probability one and the
  output is always correct (every halted configuration of positive probability has a correct
  output).  So a Las Vegas algorithm may not output a wrong answer; it may not output "fail"
  either — the paper's definition says the output is always correct, so I did not allow a
  failure symbol.  (For Theorem 1.4(b), which is *not* Las Vegas, 'none' is an allowed output,
  and the paper says so explicitly.)
* **Worst case** (`WorstCaseSteps`): "returns in at most `T` steps" is read as: the algorithm
  halts with probability one, and *every* configuration reachable with positive probability has
  `steps ≤ T` — a bound on every branch, not on an average or on a best case.  `QubitBound` is
  the same for `maxq`.
* **Output distribution.**  `outProb A c₀ s` is the probability that the output string is `s`.
  Distributions on lattice vectors are obtained as the push-forward along the (injective,
  self-delimiting) encodings; this is legitimate because the correctness clauses state that the
  output is always an encoding of a vector of the required kind.

## B. Input and output encoding (Appendix A.1)

A lattice is given by the Gram matrix of its form on a basis; vectors by coordinates; all
numbers rational.  `encNat/encInt/encRat/encVQ/encVZ/encMQ/encMZ/encFam/encLL` are plain
self-delimiting binary encodings (`encBits` prefixes the length in unary), so every input string
determines its contents uniquely, and the input is written into memory from address 0 on.  The
rank `m` is prepended; this only adds `O(log m)` bits and `β` bounds the whole string.
Outputs:  `encMZ U` for Theorem 1.1; `encFam ξ` for 1.4(a); `true :: encVZ v` versus
`noneString = [false]` for 1.4(b) (so that 'none' is distinguishable from every returned point);
`encVQ y` (coordinates, per A.1) for 1.4(c); `encLL L` (a list of lattices, each by a list of
generators, per A.1 "other lattices in the same space by bases") for 1.4(d); and, as
Corollary 1.5(b) prescribes explicitly, `encVZ (b(y,e_i))_i` for `A₁` (`dualCoords`), which
determines `y` because `G` is invertible.

## C. Lattices and the notions of Definition 1.2

A positive definite quadratic space over `ℚ` of dimension `m` with a chosen basis of the lattice
is, up to isometry, `Λ_ℚ = ℚ^m` with `b(x,y) = xᵀGy` and `Λ = ℤ^m` in coordinates; this is
exactly the data the algorithms receive, so I work in coordinates throughout:
`bil` is `b`, `latSub m` is `Λ`, `Λ_ℝ = ℝ^m` with `bilR`.
`dualSet` is `Λ^♯ = {y ∈ Λ_ℚ : b(y,Λ) ⊆ ℤ}`, literally as printed.
The norm is `‖y‖ = b(y,y)^{1/2}` (`nrm`), **not** `b(y,y)`, as Definition 1.2 insists.
Integrality is expressed by giving the Gram matrix as an *integer* matrix (`G : Matrix _ _ ℤ`,
used through `Gq`); this is equivalent to `b(Λ,Λ) ⊆ ℤ` for a Gram matrix of a basis, i.e. to
`Λ ⊆ Λ^♯`.  I did **not** assume `Λ ⊆ ℤ^m` with the standard inner product: the conventions say
an integral lattice "need not be given as a sublattice of `ℤ^m`, nor be isometric to one".
`orthSummand G L P` is `L = P ⊥ (L ∩ P^⊥)` written out (`P ≤ L` and every `x ∈ L` splits as
`p + q` with `p ∈ P`, `q ∈ L`, `b(q,P) = 0`); the two summands automatically intersect in 0
because `b` is positive definite.  `IsUnimodularLat` is `P = P^♯`, the dual being taken inside
the rational span of `P` (that is `P`'s own ambient space `P_ℚ`).  `IsIndecomposable` is
Definition 1.2 verbatim: `P ≠ 0` and its only orthogonal summands are `0` and `P`.
`IsFullRankIn S χ` is "a family of `dim Λ_ℚ = m` linearly independent vectors of `S`", and
`famNorm` is "the largest norm of its members" (`⨆`; over the nonempty finite index type
`Fin m` this is the maximum).

## D. Discrete Gaussians, (Width), statistical distance

Definition 1.3 defines `D_{Λ^♯,√Σ,c}` by `D(y) ∝ exp(-π b(y-c, Σ⁻¹(y-c)))`, so `√Σ` is only
notation and no matrix square root is needed: `gWeight` is the exponential, `gMass` the total
mass of `Λ^♯`, and `discGauss y = gWeight y / gMass` on `Λ^♯`, `0` off it.  `Σ` is given by a
rational matrix `S`; `IsSigma` says it is symmetric with respect to `b` and positive definite on
`Λ_ℝ`.  `Tr Σ⁻¹` is `Matrix.trace (toR S)⁻¹` and `‖Σ⁻¹‖` is `maxEig`, the supremum of the
eigenvalues of `Σ⁻¹`, exactly the convention fixed just before Theorem 1.4 ("for a symmetric
operator `A ≥ 0`, `‖A‖` is its largest eigenvalue").  `WidthCond` is (Width) printed verbatim,
with `ln = Real.log` and the two square roots as printed.  `statDist p q = ½ ∑ |p - q|`
(truncated subtraction in `ℝ≥0∞` makes `(p-q)+(q-p) = |p-q|`).

## E. `T(m, β)` and the constants

`TT CT m β = m^{4 log m + 4 log log 4m} · β^{C_T}` with `log = log₂ = Real.logb 2`, as in (1.1),
using real exponentiation (`rpow`).  `C_T` is "a fixed absolute constant": it is quantified
*once, outermost*, before the algorithm and before `m, β, Λ, ε, Σ, c`, in each theorem.  The
paper fixes one constant for all of Parts 1 and 4; six separate outermost constants are
equivalent to one (take the maximum), and in any case they do not depend on the input.
`poly(β)` in Corollary 1.5 is likewise `∃ Cp dp` outermost, with the bound `Cp · β^dp`.
`β` is an **upper bound** for the bit length of the input and is **not** given to the algorithm:
the statements read "for every `β ≥ 2` with `|input| ≤ β`, the bounds hold", which is the
literal reading and is stronger than giving `β` to the algorithm.

## F. Order of quantifiers

In each claim: `∃ C_T, ∃ (algorithm), ∀ m, G, (χ, t, Σ, c, ε), β, (hypotheses) → (conclusions)`.
One algorithm serves all `m, β, Λ, ε, Σ, c`; the input is quantified *before* the probabilities
and the expectation, which are then taken over the internal randomness (random bits and
measurement outcomes) of the run on that input only.  This matches "There is a Las Vegas quantum
algorithm that, given …".  In Theorem 1.4 the hypotheses on `Λ`, `ε`, `(χ_i)`, `Σ`, `c` are the
ones printed in the preamble of the theorem and of the respective part.

## G. Corollary 1.5 and "conditionally on χ and on all previous executions of A₁"

`A₀` is run on the Gram matrix; its output `adv` is random, so part (b) is required for *every*
string in the support of `A₀`'s output distribution (`0 < outProb A₀ … adv`), which is the
meaning of "the output `χ` of `A₀`" together with the conditioning on `χ`.  "Conditionally on
all previous executions of `A₁`" is vacuous in this model, and this is exactly Convention
A.9 (Independence): "every execution of an algorithm uses fresh random bits and fresh qubits.
Hence every bound for the probability of an event in one execution holds conditionally on the
results of all preceding computations."  Each execution here is an independent run of the same
kernel from `initConfig` on the same input, so the conditional distribution of the `(k+1)`-st
output given `χ` and the first `k` outputs equals the one-run distribution that the statement
bounds.  I therefore stated the one-run bound for every advice string in the support, rather
than formalising an infinite sequence of executions; nothing is lost and nothing is gained.
The clause "which have `poly(β)` bits" is rendered as a bound on the length of the output
string (and of the advice string in part (a)).

## H. Junk values and degenerate cases

* `m = 1`: `log 1 = 0` and `log log 4 = log 2 = 1`, so the exponent in (1.1) is `4` and
  `T(1,β) = 1·β^{C_T} = β^{C_T}`; `(m:ℝ) = 1 > 0`, so `rpow` is the ordinary power and nothing
  degenerates.  `m ≥ 1` is assumed in Theorem 1.4 and Corollary 1.5, and in Theorem 1.1 (where
  `GL_0(ℤ)` would make the claim trivial but also harmless).
* `Real.log`/`Real.logb` of values `≤ 1`: `log 4m ≥ 2` for `m ≥ 1`, so `log log 4m ≥ 1 > 0`; and
  `ln(8/ε) ≥ ln 16 > 0` since `0 < ε ≤ 1/2`.  `Real.log 0 = 0` and `Real.log` of a negative
  number (junk) therefore never arise in the hypotheses as stated.
* `Real.sqrt` of a negative number is `0` in Mathlib.  In `nrm` the argument is `b(x,x) ≥ 0`
  because `b` is positive definite (assumed); in (Width) the arguments are `Tr Σ⁻¹ > 0` and
  `4 ln(8/ε)‖Σ⁻¹‖ > 0` for a positive definite `Σ`.  Since (Width) is a *hypothesis*, a junk
  value there could only make the hypothesis easier to satisfy and the claim stronger, not
  weaker; and under the stated hypotheses no junk occurs.
* Division: in `ℝ≥0∞`, `x/0 = ∞` for `x ≠ 0` and `x/∞ = 0`.  `gMass` is finite and nonzero
  whenever `Σ` is positive definite (the sum converges and `0 ∈ Λ^♯` contributes
  `e^{-π b(c,Σ⁻¹c)} > 0`), so `discGauss` is a genuine probability distribution under the
  hypotheses of 1.4(c) and 1.5; no junk arises.  `8 / ε` is fine since `ε > 0`.
* `Matrix.inv` is `0` for a singular matrix; `Σ` positive definite is invertible, so `(toR S)⁻¹`
  is the true inverse under the hypotheses.
* `maxEig` uses `sSup` of the set of eigenvalues; for a `b`-symmetric positive definite `Σ⁻¹`
  this set is nonempty and bounded, so the junk value `sSup ∅ = 0` does not arise.  (Again this
  only enters a hypothesis.)
* `ℕ` subtraction occurs only in `execStep` (`a - c.addr`), guarded by `c.addr ≤ a`.
* Out-of-range wires: `bitAt` reads `false`, `updAt` ignores the write, and `Gate.ok` turns any
  such gate into the identity, so no non-unitary operation can occur; a measurement of an
  out-of-range wire deterministically yields `false` and does not create probability.
* `dualCoords` uses `Rat.num`, which is the integer `b(y,e_i)` exactly when that number is an
  integer; this holds for `y ∈ Λ^♯`, and the statement restricts to such `y`.

## I. Points where the printed statement is unusual, and what I did

* Theorem 1.4(b) asserts, inside the theorem, that the decoded point is unique if it exists.
  This is a mathematical assertion (it follows from the fact that nonzero vectors of an integral
  lattice have norm at least 1, as Remark 1.6(a) says), not a property of the algorithm; I
  stated it literally as part of the conclusion.
* Theorem 1.4(b) bounds only the number of *steps*, not the number of qubits; (c) and (d) bound
  both; (a) and Theorem 1.1 bound the expected number of steps and the number of qubits.  I
  followed the print exactly in each case.
* Theorem 1.4(a) is stated for the lattice `Λ` whose Gram matrix is the input; the algorithm of
  (a) receives only that Gram matrix, while (b), (c), (d) additionally receive a full-rank set
  of norm at most `12 m`, exactly as the preamble of Theorem 1.4 says ("In parts (b), (c) and
  (d) the input contains a full-rank set `(χ_i)` in `Λ^♯` of norm at most `12 m`").
* Theorem 1.1's hypothesis "a basis of a lattice isometric to `ℤ^m`" is rendered as the
  existence of `U ∈ GL_m(ℤ)` with `UᵀGU = I` — the same condition the algorithm must find — for
  a lattice with Gram matrix `G` is isometric to `ℤ^m` exactly when some basis change takes `G`
  to the identity.  `U ∈ GL_m(ℤ)` is `IsUnit U.det` over `ℤ`, i.e. `det U = ±1`.
* In Theorem 1.4(d), "a list of pairwise orthogonal unimodular summands" is the worst-case
  guarantee and "with probability at least `1 - ε` the list consists of all indecomposable
  unimodular summands" is the probabilistic one; the second is formalised as the total
  probability of the outputs whose set of listed sublattices is *equal* to the set of all
  indecomposable unimodular summands of `Λ`.
* Corollary 1.5(a) says `A₀` "computes" an advice string with an *expected* step bound; I read
  this as a Las Vegas-style guarantee (termination with probability one is forced by the finite
  expected step bound) with no further correctness requirement on `χ` beyond that part (b) holds
  for every `χ` the algorithm can output.
-/

end ReaderLat1A
