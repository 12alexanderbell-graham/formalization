import Mathlib

/-!
# Blind reading A of "Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE
# and GapSVP" (Anthropic, November 2026), Theorems A, B, C and Corollary 18.2.

Every formula is read from `sources/excerpt.pdf`.  The modelling choices are justified in the
long comment block at the end of the file (section "READING NOTES").
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace ReaderLat2A

/-! ## 1. Alphabet and input/output encoding -/

/-- Tape symbols (besides the blank `none`): two bits, a word separator and a query delimiter. -/
inductive Sym
  | b0
  | b1
  | sep
  | delim
  deriving DecidableEq

open Classical

def symOfBit (b : Bool) : Sym := if b then Sym.b1 else Sym.b0

/-- A word: a bit string followed by the separator (self-delimiting). -/
def encWord (w : List Bool) : List Sym := w.map symOfBit ++ [Sym.sep]

/-- Canonical binary digits of a natural number (little-endian, no leading zeros; `0 ↦ []`). -/
def bitsNat (k : ℕ) : List Bool := (Nat.digits 2 k).map (fun d => decide (d = 1))

def encNat (k : ℕ) : List Sym := encWord (bitsNat k)

/-- Sign bit followed by the binary digits of the absolute value. -/
def encInt (z : ℤ) : List Sym := encWord (decide (z < 0) :: bitsNat z.natAbs)

/-- A rational in lowest terms: numerator word, then denominator word. -/
def encRat (r : ℚ) : List Sym := encInt r.num ++ encNat r.den

def encRatVec {r : ℕ} (v : Fin r → ℚ) : List Sym := (List.ofFn fun i => encRat (v i)).flatten

def encIntVec {r : ℕ} (v : Fin r → ℤ) : List Sym := (List.ofFn fun i => encInt (v i)).flatten

/-- A list of `k` rational vectors of length `r` (the output format of all algorithms that
output vectors). -/
def encRatVecs {k r : ℕ} (v : Fin k → Fin r → ℚ) : List Sym :=
  (List.ofFn fun i => encRatVec (v i)).flatten

/-- A rational matrix: its dimensions, then its rows. -/
def encRatMat {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ) : List Sym :=
  encNat r ++ encNat c ++ (List.ofFn fun i => encRatVec (B i)).flatten

def encNatList (l : List ℕ) : List Sym := encNat l.length ++ (l.map encNat).flatten

/-- Decoding of a list of natural numbers written as words (used for qubit addresses). -/
def decodeWordsAux : List Sym → List Bool → List (List Bool) → List (List Bool)
  | [], _, acc => acc.reverse
  | Sym.sep :: r, cur, acc => decodeWordsAux r [] (cur.reverse :: acc)
  | Sym.b0 :: r, cur, acc => decodeWordsAux r (false :: cur) acc
  | Sym.b1 :: r, cur, acc => decodeWordsAux r (true :: cur) acc
  | Sym.delim :: r, _, acc => decodeWordsAux r [] acc

def natOfBits (w : List Bool) : ℕ := Nat.ofDigits 2 (w.map fun b => if b then 1 else 0)

def decodeNats (l : List Sym) : List ℕ := (decodeWordsAux l [] []).map natOfBits

/-! ## 2. Quantum states, the gate set, circuits with quantum advice (Section 19.1) -/

/-- A (not necessarily normalized) state of the qubits `0, 1, 2, …`; a computational basis
state is a function `ℕ → Bool`.  All reachable states have finite support. -/
abbrev QState := (ℕ → Bool) → ℂ

def zeroBasis : ℕ → Bool := fun _ => false

/-- All qubits in `|0⟩`. -/
def trivialState : QState := fun x => if x = zeroBasis then 1 else 0

/-- Squared norm; the weight (probability) of a branch. -/
def normSq (ψ : QState) : ℝ≥0∞ := ∑' x, ((‖ψ x‖₊ : ℝ≥0∞)) ^ 2

/-- The fixed finite universal gate set: Hadamard, NOT, controlled-NOT, Toffoli, and the
`π/8` gate `T` with its inverse; the set is closed under inverses. -/
inductive Gate
  | H
  | X
  | CNOT
  | Toff
  | T
  | Tdg
  deriving DecidableEq

def Gate.arity : Gate → ℕ
  | .H => 1 | .X => 1 | .CNOT => 2 | .Toff => 3 | .T => 1 | .Tdg => 1

def Gate.inv : Gate → Gate
  | .T => .Tdg | .Tdg => .T | g => g

def Gate.code : Gate → ℕ
  | .H => 0 | .X => 1 | .CNOT => 2 | .Toff => 3 | .T => 4 | .Tdg => 5

/-- The qubits of a gate application that are not used as controls. -/
def Gate.targets : Gate → List ℕ → List ℕ
  | .CNOT, [_, t] => [t]
  | .Toff, [_, _, t] => [t]
  | _, qs => qs

def flipAt (x : ℕ → Bool) (i : ℕ) : ℕ → Bool := Function.update x i (!x i)

def omega8 : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Action of a gate on the listed qubits (control qubits first, target last). -/
def applyGateRaw : Gate → List ℕ → QState → QState
  | .H, [a], ψ => fun x =>
      (ψ (Function.update x a false) + (if x a then -1 else 1) * ψ (Function.update x a true)) /
        ((Real.sqrt 2 : ℝ) : ℂ)
  | .X, [a], ψ => fun x => ψ (flipAt x a)
  | .CNOT, [c, t], ψ => fun x => ψ (if x c then flipAt x t else x)
  | .Toff, [c1, c2, t], ψ => fun x => ψ (if x c1 && x c2 then flipAt x t else x)
  | .T, [a], ψ => fun x => (if x a then omega8 else 1) * ψ x
  | .Tdg, [a], ψ => fun x => (if x a then (starRingEnd ℂ) omega8 else 1) * ψ x
  | _, _, ψ => ψ

/-- A malformed gate application (repeated qubits or wrong arity) acts as the identity. -/
def applyGate (g : Gate) (qs : List ℕ) (ψ : QState) : QState :=
  if qs.Nodup then applyGateRaw g qs ψ else ψ

/-- Unnormalized projection on the outcome `b` of a measurement of qubit `i`; the
probability of the outcome is the squared norm of the projection. -/
def proj (i : ℕ) (b : Bool) (ψ : QState) : QState := fun x => if x i = b then ψ x else 0

inductive COp
  | gate (g : Gate) (qs : List ℕ)
  | meas (i : ℕ)

def COp.qubits : COp → List ℕ
  | .gate _ qs => qs
  | .meas i => [i]

/-- Qubits that an operation uses other than as a control. -/
def COp.nonControl : COp → List ℕ
  | .gate g qs => g.targets qs
  | .meas i => [i]

def COp.gateTargets : COp → List ℕ
  | .gate g qs => g.targets qs
  | .meas _ => []

/-- A circuit: qubits `0, …, numQubits-1`, a sequence of gates and single-qubit measurements,
an input register, an output register and an advice register. -/
structure Circuit where
  numQubits : ℕ
  ops : List COp
  inReg : List ℕ
  outReg : List ℕ
  advReg : List ℕ

/-- Size: number of qubits, gates and measurements. -/
def Circuit.size (C : Circuit) : ℕ := C.numQubits + C.ops.length

/-- The rules of Section 19.1: the input register is used only as a control, a measured qubit
is afterwards used only as a control. -/
def Circuit.WellFormed (C : Circuit) : Prop :=
  (∀ op ∈ C.ops, ∀ i ∈ op.qubits, i < C.numQubits) ∧
  (∀ g qs, COp.gate g qs ∈ C.ops → qs.length = g.arity ∧ qs.Nodup) ∧
  (∀ i ∈ C.inReg ++ C.outReg ++ C.advReg, i < C.numQubits) ∧
  C.inReg.Nodup ∧ C.outReg.Nodup ∧ C.advReg.Nodup ∧
  (∀ i ∈ C.inReg, i ∉ C.advReg) ∧
  (∀ op ∈ C.ops, ∀ i ∈ C.inReg, i ∉ op.nonControl) ∧
  (∀ (j j' i : ℕ) (op : COp), j < j' → C.ops[j]? = some (COp.meas i) → C.ops[j']? = some op →
      i ∉ op.gateTargets)

/-- Classical description of a circuit (without its advice state). -/
def encCOp : COp → List Sym
  | .gate g qs => encNat g.code ++ encNatList qs
  | .meas i => encNat 6 ++ encNat i

def encCircuit (C : Circuit) : List Sym :=
  encNat C.numQubits ++ encNat C.ops.length ++ (C.ops.map encCOp).flatten ++
    encNatList C.inReg ++ encNatList C.outReg ++ encNatList C.advReg

/-- A circuit with quantum advice: a normalized state of its advice register. -/
structure AdvCircuit where
  C : Circuit
  adv : (Fin C.advReg.length → Bool) → ℂ
  adv_norm : ∑ b, Complex.normSq (adv b) = 1

/-- Expected value of `k` over the measurement branches of a list of operations. -/
def runOps : List COp → QState → (QState → ℝ≥0∞) → ℝ≥0∞
  | [], ψ, k => k ψ
  | COp.gate g qs :: r, ψ, k => runOps r (applyGate g qs ψ) k
  | COp.meas i :: r, ψ, k => runOps r (proj i false ψ) k + runOps r (proj i true ψ) k

/-- Probability that measuring the listed qubits gives an outcome list in `E`. -/
def measOut : List ℕ → QState → List Bool → (List Bool → Prop) → ℝ≥0∞
  | [], ψ, acc, E => if E acc.reverse then normSq ψ else 0
  | i :: r, ψ, acc, E =>
      measOut r (proj i false ψ) (false :: acc) E + measOut r (proj i true ψ) (true :: acc) E

/-- The bit that the input register holds at qubit `i` (other qubits: `0`). -/
def inputBit (C : Circuit) (input : List Bool) (i : ℕ) : Bool :=
  ((C.inReg.zip input).lookup i).getD false

/-- Initial state of a run: the input in the input register, a fresh copy of the advice in the
advice register, all other qubits `|0⟩`. -/
def AdvCircuit.initState (A : AdvCircuit) (input : List Bool) : QState := fun x =>
  if ∀ i, i ∉ A.C.advReg → x i = inputBit A.C input i then
    A.adv (fun r => x (A.C.advReg.getD r.val 0))
  else 0

/-- Probability that a run of the circuit on `input` has output (outcomes of the output
register) in `E`. -/
def AdvCircuit.prob (A : AdvCircuit) (input : List Bool) (E : List Bool → Prop) : ℝ≥0∞ :=
  runOps A.C.ops (A.initState input) (fun φ => measOut A.C.outReg φ [] E)

/-- `N` copies of an advice state on `a` qubits, copy `j` on the qubits `j*a, …, j*a+a-1`;
all other qubits `|0⟩`. -/
def copiesState (a N : ℕ) (ψ : (Fin a → Bool) → ℂ) : QState := fun x =>
  if ∀ i, N * a ≤ i → x i = false then ∏ j : Fin N, ψ (fun r => x (j.val * a + r.val)) else 0

/-! ## 3. The algorithm model: probabilistic oracle Turing machines with quantum instructions -/

structure Tape where
  cells : ℕ → Option Sym
  head : ℕ

inductive Dir
  | left
  | stay
  | right

namespace Tape

def blank : Tape := ⟨fun _ => none, 0⟩

def ofList (l : List Sym) : Tape := ⟨fun i => l[i]?, 0⟩

def read (t : Tape) : Option Sym := t.cells t.head

def write (t : Tape) (s : Option Sym) : Tape := ⟨Function.update t.cells t.head s, t.head⟩

def move (t : Tape) : Dir → Tape
  | .left => ⟨t.cells, t.head - 1⟩
  | .stay => t
  | .right => ⟨t.cells, t.head + 1⟩

/-- The word written from cell `0` up to the first blank. -/
def contents (t : Tape) : List Sym :=
  if h : ∃ i, t.cells i = none then (List.range (Nat.find h)).filterMap t.cells else []

end Tape

/-- Special operations: an (oracle) query, applying a gate to the qubits whose addresses are
written on tape 2, measuring the qubit whose address is written on tape 2. -/
inductive Op
  | query
  | gate (g : Gate)
  | meas

inductive Act (Q : ℕ)
  | step (next : Fin Q) (write : Fin 4 → Option Sym) (move : Fin 4 → Dir)
  | special (op : Op) (next : Fin Q)
  | halt

/-- A machine is a finite program: finitely many states, four tapes (0: input and work,
1: output, 2: query / qubit addresses, 3: oracle answers / measurement outcomes), and a
transition function that reads the four symbols under the heads and one fresh uniform random
bit. -/
structure Machine where
  Q : ℕ
  start : Fin Q
  trans : Fin Q → (Fin 4 → Option Sym) → Bool → Act Q

/-- A classical probabilistic (oracle) algorithm: no quantum instructions. -/
def Machine.Classical (M : Machine) : Prop :=
  ∀ s r b g nx, M.trans s r b ≠ .special (.gate g) nx ∧ M.trans s r b ≠ .special .meas nx

/-- An algorithm without oracle access (the quantum algorithms of Part 3). -/
def Machine.NoOracle (M : Machine) : Prop :=
  ∀ s r b nx, M.trans s r b ≠ .special .query nx

/-- An oracle: stateless and randomized; each query is answered by a fresh, independent
sample of a distribution that depends only on the query.  Unrestricted (no computability or
time requirement). -/
abbrev Oracle := List Sym → PMF (List Sym)

/-- A dummy oracle for algorithms without oracle access. -/
def noOracle : Oracle := fun _ => PMF.pure []

structure Config (M : Machine) where
  st : Fin M.Q
  halted : Bool
  tapes : Fin 4 → Tape
  qstate : QState
  nBatches : ℕ
  nQueries : ℕ

def Config.init (M : Machine) (input : List Sym) (ψ0 : QState) : Config M :=
  ⟨M.start, false, fun i => if i = 0 then Tape.ofList input else Tape.blank, ψ0, 0, 0⟩

def Config.output {M : Machine} (c : Config M) : List Sym := (c.tapes 1).contents

/-- Independent answers to a list of queries, each truncated to the read length. -/
def answersK (O : Oracle) (rl : List Sym → ℕ) :
    List (List Sym) → (List (List Sym) → ℝ≥0∞) → ℝ≥0∞
  | [], k => k []
  | q :: qs, k => ∑' a : List Sym, O q a * answersK O rl qs (fun as => k ((a.take (rl q)) :: as))

/-- Expected value of `k` after one action. -/
def actK (M : Machine) (O : Oracle) (rl : List Sym → ℕ) (c : Config M)
    (k : Config M → ℝ≥0∞) : Act M.Q → ℝ≥0∞
  | .halt => k { c with halted := true }
  | .step nx w mv => k { c with st := nx, tapes := fun i => ((c.tapes i).write (w i)).move (mv i) }
  | .special .query nx =>
      let qs := (c.tapes 2).contents.splitOn Sym.delim
      answersK O rl qs (fun as => k { c with
        st := nx,
        tapes := Function.update c.tapes 3 (Tape.ofList (List.intercalate [Sym.delim] as)),
        nBatches := c.nBatches + 1,
        nQueries := c.nQueries + qs.length })
  | .special (.gate g) nx =>
      k { c with st := nx, qstate := applyGate g (decodeNats (c.tapes 2).contents) c.qstate }
  | .special .meas nx =>
      let i := (decodeNats (c.tapes 2).contents).headD 0
      ∑ b : Bool, k { c with
        st := nx,
        qstate := proj i b c.qstate,
        tapes := Function.update c.tapes 3 (Tape.ofList [symOfBit b]) }

/-- One step (halted configurations are absorbing). -/
def stepK (M : Machine) (O : Oracle) (rl : List Sym → ℕ) (c : Config M)
    (k : Config M → ℝ≥0∞) : ℝ≥0∞ :=
  if c.halted then k c
  else ∑ coin : Bool, (1 / 2 : ℝ≥0∞) *
    actK M O rl c k (M.trans c.st (fun i => (c.tapes i).read) coin)

def evalAfter (M : Machine) (O : Oracle) (rl : List Sym → ℕ) :
    ℕ → Config M → (Config M → ℝ≥0∞) → ℝ≥0∞
  | 0, c, f => f c
  | t + 1, c, f => stepK M O rl c (fun c' => evalAfter M O rl t c' f)

/-- Probability (over the random bits, the oracle answers and the measurement outcomes) that
the configuration after `T` steps lies in `E`. -/
def probEvent (M : Machine) (O : Oracle) (rl : List Sym → ℕ) (input : List Sym) (ψ0 : QState)
    (T : ℕ) (E : Config M → Prop) : ℝ≥0∞ :=
  evalAfter M O rl T (Config.init M input ψ0) (fun c => if E c then normSq c.qstate else 0)

/-- Running time at most `T`: no run has positive probability of not having halted. -/
def HaltsWithin (M : Machine) (O : Oracle) (rl : List Sym → ℕ) (input : List Sym)
    (ψ0 : QState) (T : ℕ) : Prop :=
  probEvent M O rl input ψ0 T (fun c => c.halted = false) = 0

/-- Probability that the machine has halted within `T` steps with an output in `Good`. -/
def succProb (M : Machine) (O : Oracle) (rl : List Sym → ℕ) (input : List Sym) (ψ0 : QState)
    (T : ℕ) (Good : List Sym → Prop) : ℝ :=
  (probEvent M O rl input ψ0 T (fun c => c.halted = true ∧ Good c.output)).toReal

/-! ## 4. Lattices -/

abbrev Vec (r : ℕ) := Fin r → ℝ

def dot {r : ℕ} (x y : Vec r) : ℝ := ∑ i, x i * y i

/-- Euclidean norm. -/
def eucl {r : ℕ} (x : Vec r) : ℝ := Real.sqrt (∑ i, x i ^ 2)

def toR {r : ℕ} (v : Fin r → ℚ) : Vec r := fun i => (v i : ℝ)

/-- The lattice `B ℤ^r` (columns of `B` are the basis vectors). -/
def latOf {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) : Set (Vec r) :=
  {x | ∃ z : Fin r → ℤ, ∀ i, x i = ∑ j, (B i j : ℝ) * (z j : ℝ)}

/-- Dual lattice `X* = {w ∈ span X : ⟨w, X⟩ ⊆ ℤ}`. -/
def dualSet {r : ℕ} (Λ : Set (Vec r)) : Set (Vec r) :=
  {w | w ∈ Submodule.span ℝ Λ ∧ ∀ x ∈ Λ, ∃ z : ℤ, dot w x = z}

/-- `∑_{w ∈ Λ* \ {0}} ρ_{1/s}(w)`, with `ρ_{1/s}(w) = exp(-π ‖w‖² s²)`. -/
def dualMass {r : ℕ} (Λ : Set (Vec r)) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : {w : Vec r // w ∈ dualSet Λ ∧ w ≠ 0},
    ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * eucl w.1 ^ 2))

/-- Smoothing parameter `η_ε(Λ)`: the least `s > 0` with `∑_{w ∈ Λ*∖0} ρ_{1/s}(w) ≤ ε`. -/
def smoothing {r : ℕ} (ε : ℝ) (Λ : Set (Vec r)) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ dualMass Λ s ≤ ENNReal.ofReal ε}

/-- Successive minimum `λ_i(L)`. -/
def minimum {r : ℕ} (L : Set (Vec r)) (i : ℕ) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ i ≤ Module.finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ eucl x ≤ ρ})}

/-- `min_{x ∈ L} ‖x - t‖`. -/
def distTo {r : ℕ} (L : Set (Vec r)) (t : Vec r) : ℝ := sInf ((fun x => eucl (x - t)) '' L)

/-- Normalized determinant `nd(X) = (det X)^{1/r}` of the lattice with (square) basis `B`. -/
def ndOf {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) : ℝ := (|(B.det : ℝ)|) ^ (1 / (r : ℝ))

/-- Definition 1.2: linearly independent `v_1, …, v_r ∈ L` approximate the filtration by minima
of `L` within `γ`. -/
def ApproxFiltration {r : ℕ} (L : Set (Vec r)) (v : Fin r → Vec r) (γ : ℝ) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
    ∀ x ∈ L, x ∈ Submodule.span ℝ (v '' {i | eucl (v i) ≤ γ * eucl x})

/-- `L' ⊆ span{v_i : ‖v_i‖ ≤ f(L')}` for every sublattice `L' ≠ {0}` of `L`. -/
def SmoothCover {r : ℕ} (L : Set (Vec r)) (v : Fin r → Vec r)
    (f : Set (Vec r) → ℝ) : Prop :=
  ∀ L' : AddSubgroup (Vec r), (L' : Set (Vec r)) ⊆ L → L' ≠ ⊥ →
    (L' : Set (Vec r)) ⊆ Submodule.span ℝ (v '' {i | eucl (v i) ≤ f (L' : Set (Vec r))})

/-! ## 5. The problems -/

/-- Solution of `SVP_γ`. -/
def SVPsol {r : ℕ} (L : Set (Vec r)) (γ : ℝ) (v : Vec r) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧ eucl v ≤ γ * minimum L 1

/-- Solution of `SIVP_γ` (in rank `r`). -/
def SIVPsol {r : ℕ} (L : Set (Vec r)) (γ : ℝ) (v : Fin r → Vec r) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧ ∀ i, eucl (v i) ≤ γ * minimum L r

/-- Solution of `CVP_γ`. -/
def CVPsol {r : ℕ} (L : Set (Vec r)) (γ : ℝ) (t v : Vec r) : Prop :=
  v ∈ L ∧ eucl (v - t) ≤ γ * distTo L t

/-- Correct answers of `GapSVP_γ` (`true` = YES). -/
def GapSVPcorrect {r : ℕ} (L : Set (Vec r)) (γ d : ℝ) (ans : Bool) : Prop :=
  (minimum L 1 ≤ d → ans = true) ∧ (γ * d < minimum L 1 → ans = false)

/-- Definition 1.1: solutions of `SIS_{n,m,q,β}` with `β = √β2`; `A ∈ ℤ_q^{n×m}`. -/
def SISsol (n m q β2 : ℕ) (A : Fin n → Fin m → Fin q) (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ (∀ i, (q : ℤ) ∣ ∑ j, ((A i j : ℕ) : ℤ) * z j) ∧
    eucl (fun j => (z j : ℝ)) ≤ Real.sqrt β2

def encSIS {n m q : ℕ} (A : Fin n → Fin m → Fin q) : List Sym :=
  encNat n ++ encNat m ++ (List.ofFn fun i => (List.ofFn fun j => encNat (A i j)).flatten).flatten

/-- Success probability of an oracle on random instances of `SIS_{n,m,q,β}`. -/
def sisSuccess (n m q β2 : ℕ) (O : Oracle) : ℝ≥0∞ :=
  (∑ A : Fin n → Fin m → Fin q, ∑' a : List Sym,
      O (encSIS A) a * (if ∃ z : Fin m → ℤ, a = encIntVec z ∧ SISsol n m q β2 A z then 1 else 0))
    / ((q : ℝ≥0∞) ^ (n * m))

/-- A solver for `SIVP_γ` in rank `r`: on every instance (nonsingular `B ∈ ℚ^{r×r}`) its answer
is a solution with probability at least `2/3`. -/
def IsSIVPSolver (r : ℕ) (γ : ℝ) (O : Oracle) : Prop :=
  ∀ B : Matrix (Fin r) (Fin r) ℚ, B.det ≠ 0 →
    (2 / 3 : ℝ≥0∞) ≤ ∑' a : List Sym, O (encRatMat B) a *
      (if ∃ v : Fin r → Fin r → ℚ, a = encRatVecs v ∧ SIVPsol (latOf B) γ (fun i => toR (v i))
        then 1 else 0)

/-- Hermite normal form (columns are the basis): upper triangular, positive diagonal, entries to
the right of the diagonal reduced modulo the diagonal entry of their row. -/
def IsHNF {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, j < i → H i j = 0) ∧ (∀ i, 0 < H i i) ∧ (∀ i j, i < j → 0 ≤ H i j ∧ H i j < H i i)

def hnfQ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  H.map (fun z => (z : ℚ))

/-- `ω(τ) = max{0, 1 - |log τ|}` with `log = log₂`. -/
def omegaW (τ : ℝ) : ℝ := max 0 (1 - |Real.logb 2 τ|)

/-- Definition 12.2: the weight `m^{-n} ω(m / S^n)`, `S = 2^{14n}`, `m` the index (= det of the
HNF basis). -/
def Wweight (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (((H.det : ℝ)) ^ (-(n : ℝ)) * omegaW ((H.det : ℝ) / ((2 : ℝ) ^ (14 * n)) ^ n))

/-- Success probability on `W_n` of an oracle for a problem with solution relation `Sol`
(instances given by their Hermite normal form). -/
def wSuccess (n : ℕ) (Sol : Matrix (Fin n) (Fin n) ℤ → List Sym → Prop) (O : Oracle) : ℝ≥0∞ :=
  (∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsHNF H}, Wweight n H.1 *
      ∑' a : List Sym, O (encRatMat (hnfQ H.1)) a * (if Sol H.1 a then 1 else 0))
    / (∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsHNF H}, Wweight n H.1)

/-- Definition 12.1: `HSVP_g`. -/
def HSVPsol (n : ℕ) (g : ℝ) (H : Matrix (Fin n) (Fin n) ℤ) (a : List Sym) : Prop :=
  ∃ v : Fin n → ℚ, a = encRatVec v ∧ toR v ∈ latOf (hnfQ H) ∧ toR v ≠ 0 ∧
    eucl (toR v) ≤ g * ndOf (hnfQ H)

/-- Definition 12.1: `HSVP±_g` (bit `false`: primal vector, bit `true`: dual vector). -/
def HSVPpmSol (n : ℕ) (g : ℝ) (H : Matrix (Fin n) (Fin n) ℤ) (a : List Sym) : Prop :=
  ∃ (bit : Bool) (v : Fin n → ℚ), a = encWord [bit] ++ encRatVec v ∧ toR v ≠ 0 ∧
    (bit = false → toR v ∈ latOf (hnfQ H) ∧ eucl (toR v) ≤ g * ndOf (hnfQ H)) ∧
    (bit = true → toR v ∈ dualSet (latOf (hnfQ H)) ∧ eucl (toR v) ≤ g / ndOf (hnfQ H))

/-! ## 6. LWE (Definition 20.1) -/

/-- Bits per element of `ℤ_q` in the input of a circuit. -/
def lweW (q : ℕ) : ℕ := Nat.size q

def fixedBits (w x : ℕ) : List Bool := List.ofFn fun j : Fin w => x.testBit j

/-- Circuit input for `m` samples `(a_i, b_i)`, each `b_i ∈ [0,1)` truncated to `d` binary
digits. -/
def lweInput (k m q d : ℕ) (a : Fin m → Fin k → Fin q) (b : Fin m → ℝ) : List Bool :=
  (List.ofFn fun i =>
    (List.ofFn fun j => fixedBits (lweW q) (a i j)).flatten ++ fixedBits d ⌊b i * 2 ^ d⌋₊).flatten

/-- `b_i = ⟨a_i, s⟩/q + e_i mod 1`. -/
def lweB {k m q : ℕ} (a : Fin m → Fin k → Fin q) (s : Fin k → Fin q) (e : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => Int.fract ((((∑ j, (a i j : ℕ) * (s j : ℕ) : ℕ)) : ℝ) / q + e i)

def secretBits {k q : ℕ} (s : Fin k → Fin q) : List Bool :=
  (List.ofFn fun j => fixedBits (lweW q) (s j)).flatten

/-- `m` independent errors of width `α` (standard deviation `α/√(2π)`). -/
def errMeasure (m : ℕ) (α : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (α ^ 2 / (2 * Real.pi)))

/-- `m` independent uniform elements of `[0,1)`. -/
def unifMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Probability that a run on an instance of `LWE_{k,m,q,α}` with a uniform secret `s` has an
output in `E s`. -/
def lweAccept (k m q d : ℕ) (α : ℝ) (A : AdvCircuit)
    (E : (Fin k → Fin q) → List Bool → Prop) : ℝ≥0∞ :=
  (∑ a : Fin m → Fin k → Fin q, ∑ s : Fin k → Fin q,
      ∫⁻ e, A.prob (lweInput k m q d a (lweB a s e)) (E s) ∂(errMeasure m α))
    / ((q : ℝ≥0∞) ^ (m * k) * (q : ℝ≥0∞) ^ k)

/-- `a_T(∞)`: acceptance probability on `m` uniform samples. -/
def unifAccept (k m q d : ℕ) (A : AdvCircuit) : ℝ≥0∞ :=
  (∑ a : Fin m → Fin k → Fin q,
      ∫⁻ b, A.prob (lweInput k m q d a b) (fun out => out = [true]) ∂(unifMeasure m))
    / ((q : ℝ≥0∞) ^ (m * k))

/-- A `δ`-solver for `LWE_{k,m,q,α}` reading `d` binary digits of the `b_i`. -/
def IsLWESolver (k m q : ℕ) (α δ : ℚ) (d : ℕ) (A : AdvCircuit) : Prop :=
  A.C.inReg.length = m * (k * lweW q + d) ∧ A.C.outReg.length = k * lweW q ∧
    ENNReal.ofReal δ ≤ lweAccept k m q d α A (fun s out => out = secretBits s)

/-- A `δ`-distinguisher for `LWE_{k,m,q,α}` reading `d` binary digits of the `b_i`. -/
def IsLWEDistinguisher (k m q : ℕ) (α δ : ℚ) (d : ℕ) (A : AdvCircuit) : Prop :=
  A.C.inReg.length = m * (k * lweW q + d) ∧ A.C.outReg.length = 1 ∧
    (δ : ℝ) ≤ |(lweAccept k m q d α A (fun _ out => out = [true])).toReal -
      (unifAccept k m q d A).toReal|

/-! ## 7. GapSVP as a circuit (Corollary 18.2) -/

def symBits : Sym → List Bool
  | .b0 => [true, false, false]
  | .b1 => [true, false, true]
  | .sep => [true, true, false]
  | .delim => [true, true, true]

/-- An instance written into an input register of `R` qubits (three bits per symbol, padded
with zeros). -/
def padInput (R : ℕ) (x : List Sym) : List Bool :=
  x.flatMap symBits ++ List.replicate (R - (x.flatMap symBits).length) false

/-- A solver for `GapSVP_γ` in rank `r` as a circuit (without quantum advice) for the instances
`(B, d)` of bit length at most `bound`. -/
def IsGapSVPCircuit (r : ℕ) (γ : ℚ) (bound : ℕ) (A : AdvCircuit) : Prop :=
  A.C.advReg = [] ∧ 3 * bound ≤ A.C.inReg.length ∧ A.C.outReg.length = 1 ∧
  ∀ (B : Matrix (Fin r) (Fin r) ℚ) (d : ℚ), B.det ≠ 0 → 0 < d →
    (encRatMat B ++ encRat d).length ≤ bound →
    (2 / 3 : ℝ≥0∞) ≤ A.prob (padInput A.C.inReg.length (encRatMat B ++ encRat d))
      (fun out => ∃ ans : Bool, out = [ans] ∧ GapSVPcorrect (latOf B) γ d ans)

/-! ## 8. The claims -/

/-- Theorem A(a). -/
theorem reading_thm_A_a :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p rl : Polynomial ℕ), M.Classical ∧
    ∀ (n m q β2 : ℕ) (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ β2 → 0 < δ → δ ≤ 1 →
    (q : ℝ) ≥ C * Real.sqrt β2 * Real.sqrt (n * Real.logb 2 n) →
    ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    let β : ℝ := Real.sqrt β2
    let ε : ℝ := ((δ : ℝ) / (n * m)) ^ C
    let input := encNat n ++ encNat m ++ encNat q ++ encNat β2 ++ encRat δ ++ encRatMat B
    let T := p.eval (input.length + m + ⌈(1 / δ : ℚ)⌉₊)
    let readLen : List Sym → ℕ := fun qry =>
      rl.eval (qry.length + (encNat n ++ encNat m ++ encNat q ++ encNat β2).length)
    (∀ O : Oracle, HaltsWithin M O readLen input trivialState T) ∧
    (∀ O : Oracle, ENNReal.ofReal δ ≤ sisSuccess n m q β2 O →
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M O readLen input trivialState T (fun out =>
        ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
          LinearIndependent ℝ (fun i => toR (v i)) ∧ (∀ i, toR (v i) ∈ latOf B) ∧
          SmoothCover (latOf B) (fun i => toR (v i))
            (fun L' => C * β * Real.sqrt n * smoothing ε L') ∧
          ApproxFiltration (latOf B) (fun i => toR (v i))
            (C * β * Real.sqrt (n * Real.logb 2 (n * m / δ))))) := by
  sorry

/-- Theorem A(b). -/
theorem reading_thm_A_b :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p rl : Polynomial ℕ), M.Classical ∧
    ∀ (n m q β2 : ℕ) (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ β2 → 0 < δ → δ ≤ 1 →
    (q : ℝ) ≥ C * Real.sqrt β2 * Real.sqrt (n * Real.logb 2 n) →
    ∀ (B0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ) (t : Fin (n - 1) → ℚ), B0.det ≠ 0 →
    let β : ℝ := Real.sqrt β2
    let input := encNat n ++ encNat m ++ encNat q ++ encNat β2 ++ encRat δ ++ encRatMat B0 ++
      encRatVec t
    let T := p.eval (input.length + m + ⌈(1 / δ : ℚ)⌉₊ + ⌈β⌉₊)
    let readLen : List Sym → ℕ := fun qry =>
      rl.eval (qry.length + (encNat n ++ encNat m ++ encNat q ++ encNat β2).length)
    (∀ O : Oracle, HaltsWithin M O readLen input trivialState T) ∧
    (∀ O : Oracle, ENNReal.ofReal δ ≤ sisSuccess n m q β2 O →
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M O readLen input trivialState T (fun out =>
        ∃ v : Fin (n - 1) → ℚ, out = encRatVec v ∧
          CVPsol (latOf B0) (C * β * Real.sqrt (n * Real.logb 2 (n * m * β / δ)))
            (toR t) (toR v))) := by
  sorry

/-- Theorem B(a), with the statement on non-adaptive queries. -/
theorem reading_thm_B_a :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p rl : Polynomial ℕ), M.Classical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ ((2 : ℤ) - n) ≤ δ → δ ≤ 1 →
    ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    let input := encNat n ++ encRat g ++ encRat γ ++ encRat δ ++ encRatMat B
    let T := p.eval (input.length + ⌈(1 / δ : ℚ)⌉₊)
    let readLen : List Sym → ℕ := fun qry => rl.eval (qry.length + (encNat n ++ encRat g).length)
    (∀ O : Oracle, HaltsWithin M O readLen input trivialState T ∧
      probEvent M O readLen input trivialState T
        (fun c => 1 < c.nBatches ∨ C * n ^ 2 / δ < c.nQueries) = 0) ∧
    (∀ O : Oracle, ENNReal.ofReal δ ≤ wSuccess n (HSVPpmSol n g) O →
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M O readLen input trivialState T (fun out =>
        ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
          SIVPsol (latOf B) (C * Real.sqrt n * g) (fun i => toR (v i)))) := by
  sorry

/-- Theorem B(b). -/
theorem reading_thm_B_b :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p rl : Polynomial ℕ), M.Classical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ ((2 : ℤ) - n) ≤ δ → δ ≤ 1 →
    ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    let input := encNat n ++ encRat g ++ encRat γ ++ encRat δ ++ encRatMat B
    let T := p.eval (input.length + ⌈(1 / δ : ℚ)⌉₊)
    let readLen : List Sym → ℕ := fun qry => rl.eval (qry.length + (encNat n ++ encRat γ).length)
    let factor : ℝ := C * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 n) * (γ : ℝ) ^ 2
    (∀ O : Oracle, HaltsWithin M O readLen input trivialState T) ∧
    (∀ O : Oracle, IsSIVPSolver n γ O →
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M O readLen input trivialState T (fun out =>
        ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
          ApproxFiltration (latOf B) (fun i => toR (v i)) factor ∧
          ∃ i, SVPsol (latOf B) factor (toR (v i)))) := by
  sorry

/-- Theorem B(c). -/
theorem reading_thm_B_c :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p rl : Polynomial ℕ), M.Classical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ ((2 : ℤ) - n) ≤ δ → δ ≤ 1 →
    ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    let input := encNat n ++ encRat g ++ encRat γ ++ encRat δ ++ encRatMat B
    let T := p.eval (input.length + ⌈(1 / δ : ℚ)⌉₊)
    let readLen : List Sym → ℕ := fun qry => rl.eval (qry.length + (encNat n ++ encRat g).length)
    (∀ O : Oracle, HaltsWithin M O readLen input trivialState T) ∧
    (∀ O : Oracle, ENNReal.ofReal δ ≤ wSuccess n (HSVPsol n g) O →
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M O readLen input trivialState T (fun out =>
        ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
          ApproxFiltration (latOf B) (fun i => toR (v i))
            (C * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 (n / δ)) * (g : ℝ) ^ 2))) := by
  sorry

/-- Theorem C (δ-solver or δ-distinguisher; every sublattice; time and number of copies). -/
theorem reading_thm_C :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (p : Polynomial ℕ), M.NoOracle ∧
    ∀ (n k m q : ℕ) (α δ : ℚ), 2 ≤ n → 2 ≤ k → 1 ≤ m → 2 ≤ q → n ≤ k →
    0 < α → α < 1 → 0 < δ → δ ≤ 1 → (α : ℝ) * q ≥ 2 * Real.sqrt n →
    ∀ (A : AdvCircuit) (d : ℕ) (isDist : Bool), A.C.WellFormed →
    (if isDist then IsLWEDistinguisher k m q α δ d A else IsLWESolver k m q α δ d A) →
    ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    let ε : ℝ := ((δ : ℝ) / (n * m * Real.log (2 / (α : ℝ)))) ^ C
    let input := encNat k ++ encNat m ++ encNat q ++ encRat α ++ encRat δ ++ encNat d ++
      encWord [isDist] ++ encCircuit A.C ++ encRatMat B
    let X := ⌈((m : ℚ) / δ)⌉₊ + Nat.size q + A.C.size + (encRatMat B).length +
      (encRat α).length + (encRat δ).length
    let N := p.eval X
    let ψ0 := copiesState A.C.advReg.length N A.adv
    HaltsWithin M noOracle (fun _ => 0) input ψ0 (p.eval X) ∧
    1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M noOracle (fun _ => 0) input ψ0 (p.eval X) (fun out =>
      ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
        LinearIndependent ℝ (fun i => toR (v i)) ∧ (∀ i, toR (v i) ∈ latOf B) ∧
        SmoothCover (latOf B) (fun i => toR (v i))
          (fun L' => (C * n / (α : ℝ)) * smoothing ε L')) := by
  sorry

/-- Corollary 18.2 (with its "in particular" clause as a second conjunct). -/
theorem reading_cor_18_2 :
    ∃ (φ : Polynomial ℕ) (C : ℝ), 0 < C ∧ ∃ (M : Machine) (p : Polynomial ℕ), M.NoOracle ∧
    (∀ (n m : ℕ) (γ' : ℚ), 2 ≤ n → max n 50 ≤ m → 1 ≤ γ' → (γ' : ℝ) ≤ (1.1 : ℝ) ^ m →
      (7 * (γ' : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)) ^ ((n : ℝ) / m) ≤ 0.2 * Real.sqrt m →
      ∀ A : AdvCircuit, A.C.WellFormed →
      IsGapSVPCircuit (m + 1) γ' (φ.eval (m + (encRat γ').length)) A →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
      let input := encNat m ++ encRat γ' ++ encCircuit A.C ++ encRatMat B
      let T := p.eval (m + A.C.size + (encRat γ').length + (encRatMat B).length)
      HaltsWithin M noOracle (fun _ => 0) input trivialState T ∧
      1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ succProb M noOracle (fun _ => 0) input trivialState T
        (fun out => ∃ v : Fin n → Fin n → ℚ, out = encRatVecs v ∧
          ApproxFiltration (latOf B) (fun i => toR (v i))
            (C * n * Real.sqrt (m * Real.logb 2 m) * γ'))) ∧
    (∀ c : ℝ, ∃ K : ℝ, ∀ (n : ℕ) (γ' : ℚ), 2 ≤ n → 1 ≤ γ' → (γ' : ℝ) ≤ (n : ℝ) ^ c →
      ∃ m : ℕ, max n 50 ≤ m ∧ (m : ℝ) ≤ K * n ∧ (γ' : ℝ) ≤ (1.1 : ℝ) ^ m ∧
        (7 * (γ' : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)) ^ ((n : ℝ) / m) ≤ 0.2 * Real.sqrt m ∧
        C * n * Real.sqrt (m * Real.logb 2 m) * γ' ≤
          K * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 n) * γ') := by
  sorry

end ReaderLat2A

/-
================================================================================================
READING NOTES (reader A).  Every formula was read from the PDF (excerpt pages 1-12, rendered at
high resolution); the text extraction was only used to locate passages.
================================================================================================

A. ALGORITHM MODEL (Section 1.1, Section 19.1)
------------------------------------------------
* An algorithm is a `Machine`: a FINITE program (finitely many states `Fin Q`, a transition
  table on the finite set of (state, four read symbols, one coin)), fixed by the existential
  quantifier of each theorem BEFORE all parameters and inputs ("there are ... algorithms with the
  following property").  It is not a function of its input.  Each step reads/writes one cell of
  each of four tapes and moves the heads by at most one cell, so no step does unbounded
  arithmetic and no real number is stored: inputs and outputs are strings over a 4-letter
  alphabet (`Sym`), the bit lengths are the lengths of these strings (2 bits per symbol, so equal
  to the binary bit length up to a constant factor, which every "polynomial in the bit length"
  absorbs).  A fixed number (4) of tapes is no loss: multi-tape machines are simulated with
  polynomial (in fact quadratic) overhead.
* Classical probabilistic algorithm: `M.Classical` (no quantum instruction).  Randomness: every
  step reads one fresh uniform random bit ("The algorithms of our theorems use uniform random
  bits").  The exact real/Gaussian samples used in the paper's descriptions are, as the paper says,
  replaced by random bits in the appendices; the claims are about the bit-level algorithm.
* Quantum algorithm (Section 19.1: "a classical algorithm that may generate circuits, run them on
  fresh qubits and on the copies of an advice state that it is given, and read the outcomes; ...
  preparing a qubit counts as one step, and so does reading, writing or applying a gate or a
  measurement"): `M.NoOracle`; the same machine may in one step apply a gate of the fixed gate set
  to qubits whose binary addresses are written on tape 2, or measure one addressed qubit in the
  computational basis (outcome written on tape 3).  The quantum memory is the qubits 0,1,2,...;
  untouched qubits are |0>, i.e. "fresh"; since one step touches at most 3 qubits, the number of
  qubits prepared is at most 3T plus the advice qubits, so "preparing a qubit counts as one step"
  holds up to a constant factor.  Choice: quantum memory persists between instructions (a
  quantum RAM).  The paper's wording ("generate circuits ... run them") could be read as runs of
  separate circuits on fresh qubits plus the advice copies; the QRAM model is the standard
  polynomially equivalent model of a classical machine controlling a quantum circuit with
  intermediate measurements (it is what "a reduction may also apply, as part of a larger circuit,
  a circuit without measurements ... and the inverse of this circuit" needs).  It gives no
  post-selection: the probability of an event is the total squared norm of the (unnormalized)
  branches, summed over all measurement outcomes, never conditioned.
* Gate set: H, NOT, CNOT, Toffoli, T = diag(1, e^{i pi/4}) and T^dagger.  It contains the gates
  the paper requires, is closed under inverses, and is universal in the density sense required
  ({H, T, CNOT} is dense in U(2^k) up to a global phase); entries are computable to 2^{-j} in time
  poly(j).  The paper fixes "a" gate set with these properties; any two such sets are
  polynomially equivalent (Solovay-Kitaev), but the given circuits are written in MY gate set.
* Oracles (Section 1.1): `Oracle := List Sym -> PMF (List Sym)`.  Stateless: every query is
  answered by a fresh independent sample from a distribution that depends only on the query
  string (`answersK`); randomized; unrestricted (an arbitrary, possibly non-computable, function),
  as the reductions must work for every oracle.  A query counts as one step.  Reading rule: the
  answer is truncated to `readLen q = rl(|q| + |parameters of the problem|)` symbols, where the
  polynomial `rl` is chosen existentially together with the algorithm, before the input (Section
  1.1: "the maximal bit length may be replaced by an upper bound for it that is polynomial in the
  bit lengths of the instance and of the parameters of the problem").  I did NOT use the exact
  maximal bit length of a solution of the queried instance: its value can depend on lambda_1 etc.,
  so truncating there would leak information through the length of a long answer.  A larger `rl`
  only lets the algorithm see more ADVERSARIAL bits (the theorem is for every oracle), so the
  existential choice of `rl` does not make a claim easier in any substantive way.
  "Problem parameters" used: SIS: n,m,q,beta^2; SIVP_gamma: n, gamma; HSVP_g, HSVP+-_g: n, g.
* Queries are made in batches (`Op.query` sends all queries written on tape 2, separated by
  `delim`; the answers are independent).  A batch counts as ONE step; writing r queries costs at
  least r steps anyway, so this changes running times by at most a factor 2.  Batches are what
  makes "non-adaptive" expressible: Theorem B(a)'s "makes O(n^2/delta) non-adaptive queries" is
  read as: with probability 1 the algorithm makes at most ONE batch, containing at most
  C n^2/delta queries, i.e. all queries are fixed (from the input and the coins) before any answer
  is seen.  (`nBatches`, `nQueries` count these.)  Choice: this is claimed for EVERY oracle, like
  the running time.
* Probability (`probEvent`, `evalAfter`): expectation over the coins (1/2 each), the oracle answers
  (the PMF) and the measurement outcomes (squared norms of the projections), defined by recursion
  on the number of steps in [0, infinity]; no normalization proof is needed and no sum can be
  "junk" (ENNReal tsums).  "With probability at least 1 - 2^{-n}": for every fixed admissible
  input and every fixed oracle (resp. circuit and advice) satisfying the hypothesis, over the
  algorithm's coins, the oracle's answers and the quantum measurements; the oracle is quantified
  OUTSIDE the probability.  Stated as `1 - 2^(-n) <= (prob).toReal`; if a probability were the junk
  value infinity, `toReal` gives 0 and the claim becomes harder, never easier.
* Running time: `HaltsWithin ... T`: the probability of not having halted after T steps is 0,
  i.e. EVERY run (of positive probability) halts within T steps (worst case, not expected time).
  T is `p.eval(...)` for a polynomial `p : Polynomial N` chosen existentially before the input
  (together with the algorithm and C).  A polynomial in several quantities is expressed as a
  univariate polynomial of their sum (equivalent, since polynomials with nonnegative coefficients
  in several variables are bounded by one of the sum and conversely).  Real quantities enter as
  ceilings: ceil(1/delta), ceil(beta), ceil(m/delta); "log q" enters as `Nat.size q` (= bit length
  of q, within 1 of log q).  Success is measured at the same time T (event `halted = true` and good
  output), so the two parts together say "halts within T and succeeds with prob >= 1-2^{-n}".
  Time is claimed for EVERY oracle (Theorem A says "For every oracle"; in Theorem B "they run in
  time polynomial" is stated for the algorithms with access to an oracle, read the same way) and
  for every admissible parameter/input, but under the theorem's hypotheses on the parameters.
* Input encoding: self-delimiting words: naturals in canonical binary, integers with sign bit,
  rationals as (num, den) in lowest terms, matrices with their dimensions and then the rows,
  circuits by (numQubits, ops, registers) -- the advice state is NOT part of the classical
  description, it is given as N copies in the initial quantum memory (`copiesState`).  The input
  of each algorithm is the concatenation of the encodings of exactly the data the theorem says it
  is given (Theorem A: n, m, q, beta^2, delta and B, resp. B_0, t; Theorem B: n, g, gamma, delta, B;
  Theorem C: k, m, q, alpha, delta, the number d of digits and the solver/distinguisher bit
  (Definition 20.1(b): "this number and a bit ... are given to the algorithm together with the
  circuit"), the circuit, the basis; Corollary 18.2: m, gamma', the circuit, the basis).
* Output encoding: the output tape content must be EXACTLY the canonical encoding of the claimed
  object (`out = encRatVecs v`, `out = encRatVec v`).  The encoding is injective (self-delimiting
  canonical words, number of vectors and their length fixed by n), so `exists v, out = enc v /\
  P v` is decoding; no junk decoding can help.  Vectors are output by their rational coordinates.

B. CIRCUITS, ADVICE, "GIVEN AS A CIRCUIT" (Section 19.1, Definition 19.1, Definition 20.1)
-------------------------------------------------------------------------------------------------
* `Circuit`: qubits 0..numQubits-1, a list of gates/single-qubit measurements, an input register,
  an output register, an advice register; size = qubits + gates + measurements.
  `Circuit.WellFormed`: indices in range, gates with the right arity and distinct qubits,
  registers duplicate-free, input and advice registers disjoint, the input register "used only as
  a control" (never a target of a gate, never measured), and "a measured qubit is afterward used
  only as a control" (never again the target of a gate).
* `AdvCircuit`: a circuit with quantum advice, a normalized state of the advice register (may be
  on 0 qubits = empty advice).  Run (`AdvCircuit.prob`): input bits in the input register, a FRESH
  copy of the advice in the advice register, all other qubits |0>, the circuit applied, and the
  output register measured at the end.  Choice: output qubits that were measured during the
  circuit are measured again at the end; by the well-formedness rule they are afterwards only
  controls, so in each branch they are still in the measured basis state and the second
  measurement reproduces the first outcome: same distribution as "the outcomes of the
  measurements of the output register".  Distinct runs use distinct copies, so runs are
  independent (one copy per run, Definition 20.1 / Section 18.1).
* "Given a delta-solver or a delta-distinguisher as a circuit, copies of its advice": the
  algorithm's classical input contains the circuit description, and its initial quantum memory
  holds N = p(X) copies of the advice state (copy j on qubits j*a .. j*a+a-1, a = advice size),
  where p is the same polynomial as for the time and X = ceil(m/delta) + size(q) + size of circuit
  + bit lengths of the basis, alpha, delta.  The algorithm runs the circuit (and, if it wishes, the
  measurement-free circuit D-circ and its inverse, which it can build since the gate set is closed
  under inverses) by issuing the gates itself on its own qubits.  The algorithm does NOT get the
  advice as a classical description, only the copies.
* Corollary 18.2: "a solver for GapSVP_gamma' in rank m+1 (Section 1.1) as a circuit for the
  instances of bit length at most phi(m+b_0)": `IsGapSVPCircuit`: a well-formed circuit with EMPTY
  quantum advice (no copies of advice are given in the corollary; classical advice can be in the
  circuit through NOT gates), one output bit (true = YES), an input register of at least
  3*phi(m+b_0) qubits, and for every instance (B, d) (B nonsingular rational (m+1)x(m+1), d > 0
  rational) whose encoding has at most phi(m+b_0) symbols, a correct answer with probability at
  least 2/3, the instance written 3 bits per symbol and padded with zeros.  b_0 = bit length of
  gamma' (= length of `encRat gamma'`).

C. LWE (Section 18.1, Definition 20.1)
--------------------------------------
* Instance of LWE_{k,m,q,alpha}: a_i uniform in Z_q^k, s uniform in Z_q^k, e_i independent
  Gaussian of width alpha = standard deviation alpha/sqrt(2 pi), i.e. `gaussianReal 0
  (alpha^2/(2 pi))`, b_i = <a_i,s>/q + e_i mod 1 (`Int.fract`).  The circuit reads b_i truncated to
  d binary digits (floor(b_i 2^d), d bits) and each element of Z_q in `Nat.size q` bits
  (convention for the fixed-length input register: input register length m(k*size(q)+d)); a
  solver outputs s in k*size(q) bits.  Acceptance probabilities are integrals (`lintegral`) over
  the continuous errors (resp. Lebesgue on [0,1)^m for uniform samples) and uniform averages over
  a and s, exactly as in Definition 20.1(c).  delta-solver: Pr[output = s] >= delta;
  delta-distinguisher: |a_T(alpha) - a_T(infinity)| >= delta.
* The paper writes "suppose that alpha q >= 2 sqrt n" (n the lattice rank, not k) - stated so.

D. LATTICES AND THE DEFINITIONS IN THE CLAIMS
---------------------------------------------
* Vectors: `Fin r -> R` with the EUCLIDEAN norm `eucl` (not Mathlib's sup norm on pi types).
  L = B Z^r for nonsingular B in Q^{r x r}, columns = basis (`latOf`).  Sublattice of L: any
  additive subgroup L' of R^r contained in L, of any rank (Section 2.1: "The sublattices of a
  lattice are its subgroups, of any rank"); L' /= {0} is `L' /= bot`.  span = `Submodule.span R`.
* Dual: X* = {w in span X : <w, X> in Z} (Section 2.1), relative to span L' for a sublattice.
* Smoothing parameter: eta_eps(Lambda) = least s > 0 with sum over nonzero w in Lambda* of
  rho_{1/s}(w) = exp(-pi ||w||^2 s^2) at most eps (Section 1.1; rho_s(x) = e^{-pi||x||^2/s^2}).
  Written as `sInf`; the mass is continuous and decreasing in s, so the infimum is attained (a
  least element) for every nonzero lattice.  If the set were empty, `sInf` = 0 and the claimed
  bound C beta sqrt(n) * 0 = 0 would make the claim FALSE (L' nonzero is not in span of the empty
  family), so the junk value cannot make a claim easier.
* Successive minima lambda_i(L) = inf{rho >= 0 : dim span{x in L : ||x|| <= rho} >= i} (`minimum`).
* Definition 1.2 (`ApproxFiltration`): v_1..v_r linearly independent in L and every x in L is a
  real linear combination of those v_i with ||v_i|| <= gamma ||x||.  "Within gamma >= 1": the
  requirement gamma >= 1 is not added; for gamma < 1 the property is false anyway (a shortest
  nonzero x would need a nonzero v_i shorter than lambda_1), so nothing changes.
* nd(X) = (det X)^{1/n} with det X = det(B^T B)^{1/2} = |det B| for a square basis (`ndOf`); for
  an instance of W_n, nd = (index m)^{1/n}.  Used in Definition 12.1 (HSVP_g: nonzero vector of
  Lambda of norm <= g nd(Lambda); HSVP+-_g: that, or a nonzero vector of Lambda* of norm
  <= g / nd(Lambda), with a bit saying which; encoded as one-bit word then the vector).
* SIS (Definition 1.1): A in Z_q^{n x m} (entries `Fin q`), solution z in Z^m \ {0}, Az = 0 mod q,
  ||z|| <= beta.  beta >= 1 with beta^2 in Z is encoded by the natural number beta2 = beta^2 >= 1,
  beta = sqrt(beta2) (so the algorithm is given beta^2, as the theorem says).  Random instances:
  uniform A.  Success probability of an oracle: Pr over uniform A and the oracle's randomness that
  the answer (the full answer string) is the encoding of a solution.
* SVP_gamma, SIVP_gamma, CVP_gamma, GapSVP_gamma (Section 1.1) for lattices of rank r given by a
  nonsingular basis in Q^{r x r} ("in rank r").  GapSVP answers: true = YES; YES is required if
  lambda_1 <= d, NO if lambda_1 > gamma d, both correct otherwise.  Solver (Section 1.1): for EVERY
  instance, the answer is a solution with probability at least 2/3 (`IsSIVPSolver`,
  `IsGapSVPCircuit`).
* W_n (Definition 12.2): S = 2^{14n}, omega(tau) = max{0, 1 - |log tau|} with log = log_2
  (Section 2.1: "We write log = log_2 and ln = log_e"; consistent with the printed consequence
  S^n/2 < m < 2 S^n on the support).  Probability of a sublattice of index m proportional to
  m^{-n} omega(m/S^n).  Instances are given by their Hermite normal form (Section 13.2 is not in
  the excerpt): CHOICE: column HNF (lattice = H Z^n), H upper triangular, positive diagonal,
  0 <= H_ij < H_ii for j > i.  Full-rank sublattices of Z^n correspond bijectively to such H, and
  m = det H, so W_n is written as a weighted sum over HNF matrices (`wSuccess`), normalized by the
  total weight (finite and positive in fact; if it were 0, x/0 = infinity for x /= 0 would make
  the hypothesis "success >= delta" true for MORE oracles, so the claim would become harder, not
  easier).  Another HNF
  convention changes only the query format, by a polynomial-time conversion.

E. QUANTIFIERS AND CONSTANTS
----------------------------
* Theorem A: "There is an absolute constant C ... two classical probabilistic algorithms": split
  into two theorems, each with its own `exists C > 0`.  This is equivalent to one shared C: every
  occurrence of C is monotone in the right direction (q >= C beta sqrt(n log n) is a stronger
  hypothesis for larger C; eps = (delta/(nm))^C decreases as C grows because delta/(nm) < 1, so
  eta_eps increases; the bounds C beta ... increase), hence the maximum of the two constants works
  for both.  Same for B(a), B(b), B(c) (n >= C, the factors, and the query bound C n^2/delta are
  monotone), where the O(n^2/delta) constant is also taken to be C (equivalent by the same
  argument).  C > 0 is required (Section 2.1: "The letter C denotes a positive constant").
* Theorem A(a): the two conclusions (the sublattice/eta statement and the approximation of the
  filtration within C beta sqrt(n log(nm/delta))) are required JOINTLY with probability
  >= 1 - 2^{-n} ("these vectors"); linear independence and membership in L are stated.
* Theorem A(b): CVP within C beta sqrt(n log(nm beta/delta)) on L_0 = B_0 Z^{n-1};
  min_{x in L_0} ||x-t|| is `distTo` (sInf of a nonempty set bounded below by 0, attained).
  Time polynomial in input bit length, m, 1/delta and beta (as ceil beta).
* Theorem B: n >= C (n natural, C real), g > 0, gamma >= 1, delta in [2^{2-n}, 1] rational;
  (b) the factor is C n^{3/2} sqrt(log n) gamma^2 and "in particular it solves SVP within this
  factor" is included as: some output vector is an SVP solution within the same factor.  (c) the
  factor is C n^{3/2} sqrt(log(n/delta)) g^2.  (a) SIVP within C sqrt(n) g, plus the
  non-adaptivity statement (see A).
* Theorem C: one quantum algorithm for both the solver and the distinguisher case (the bit tells
  which), every sublattice L' /= {0} of L, eps = (delta/(n m ln(2/alpha)))^C with ln natural, bound
  (C n/alpha) eta_eps(L'); time and number of copies bounded by the same polynomial in m/delta,
  log q, circuit size, bit lengths of basis, alpha, delta; exactly that many copies are given.
* Corollary 18.2: exists phi (a polynomial, `Polynomial N`), a constant C (for the O(.)), a quantum
  algorithm and a time polynomial, all before n, m, gamma'.  Hypotheses: n >= 2, m >= max{n,50},
  1 <= gamma' <= 1.1^m, (7 gamma' m^{3/2})^{n/m} <= 0.2 sqrt m.  Conclusion: vectors approximating
  the filtration by minima within C n sqrt(m log m) gamma' (n linearly independent lattice vectors
  as in Definition 1.2), time polynomial in m, circuit size, bit lengths of gamma' and the basis.
  The "in particular" sentence is added as a second conjunct: for every constant c there is K
  such that for n >= 2 and 1 <= gamma' <= n^c some m <= K n satisfies all hypotheses on m and then
  C n sqrt(m log m) gamma' <= K n^{3/2} sqrt(log n) gamma'.

F. REAL / NATURAL-NUMBER DETAILS AND JUNK VALUES
-----------------------------------------------
* log = `Real.logb 2`, ln = `Real.log`, sqrt = `Real.sqrt`, x^{3/2}, (.)^C, (.)^{n/m}, (.)^{1/n},
  m^{-n}: `Real.rpow` with POSITIVE bases in all occurrences (delta/(nm) > 0, delta/(nm ln(2/alpha))
  > 0 because alpha < 1, 7 gamma' m^{3/2} > 0, det of a nonsingular/HNF matrix /= 0).
* log of 0 or 1: arguments are n >= 2, nm/delta >= 2, nm beta/delta >= 2, n/delta >= n (Theorem B,
  n >= C, and C may be taken >= 2 by the prover; for n = 1 the printed factor C n^{3/2} sqrt(log n)
  is 0 and the claim would be false, which junk cannot make easier), m >= 50.
* sqrt of negatives: all arguments are >= 0 under the hypotheses.
* N subtraction: n - 1 with n >= 2; `R - length` in `padInput` is never truncated because the
  register has at least 3*phi(m+b_0) qubits; tape head moving left at cell 0 stays (standard).
* Division by 0: delta > 0, alpha > 0, n m > 0, nd > 0; in ENNReal divisions the denominators are
  q^{nm} > 0 and the positive finite total weight of W_n.
* sInf of empty sets: discussed for eta, lambda_i (the sets are nonempty for i <= rank), distTo.
* tsums are in ENNReal (no summability junk); `lintegral` of the circuit acceptance probability
  is of a measurable function (it depends on e only through finitely many floor/fract values).
* Probabilities are <= 1 in this model (coins 1/2, PMFs, unitary gates, normalized advice), and
  are compared through `toReal`, so an infinite junk value could only make a claim harder.

G. WHY THE MODEL IS NEITHER TOO STRONG NOR TOO WEAK
----------------------------------------------------
* Not too strong: algorithms are fixed finite programs chosen before the input; time counts
  Turing-machine steps (bit lengths matter, no unbounded arithmetic, no free reals); the oracle
  is stateless and answers depend only on the query; answers are truncated at a polynomial in
  the bit lengths of the query and the problem's parameters (no extra information beyond what
  such answers can carry); no post-selection; quantum steps are single gates of a fixed finite
  gate set or single-qubit measurements, each one step; advice only as the given number of copies.
* Not too weak: the oracle may be any (even non-computable, any-time) randomized function, as in
  Section 1.1; the algorithms get exactly the inputs the theorems list; the readable answer length
  may be any polynomial chosen with the algorithm (so every solution can be read in full); a
  multi-tape probabilistic TM with an oracle and quantum-RAM instructions captures every
  polynomial-time classical/quantum algorithm up to polynomial overhead; batching changes times
  by at most a constant factor; output must only be in a canonical format, which is
  polynomial-time computable from any reasonable format.
* Remaining deviations I am aware of: (1) one batch = one step (constant factor); (2) persistent
  quantum memory (QRAM) instead of possibly "separate circuit runs" (polynomially equivalent);
  (3) my gate set, HNF convention, fixed-width input formats for circuits and the 3-bit padding
  are conventions the excerpt leaves open (Section 13.2 and the exact circuit input formats are
  not in the excerpt); (4) the final measurement of already-measured output qubits (equivalent
  under the well-formedness rules).
-/
