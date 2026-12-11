import Mathlib

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory

namespace ReaderLat3B

/-! ## 0. Encodings, bit lengths, norms -/

/-- Self-delimiting binary encoding of a natural number: bits (little endian) each doubled,
then the terminator `01`. -/
def encNat (n : ℕ) : List Bool := (Nat.bits n).flatMap (fun b => [b, b]) ++ [false, true]

def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Rationals are encoded in lowest terms (`ℚ` is canonical in Lean): numerator, denominator. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

def encVec {n : ℕ} (v : Fin n → ℚ) : List Bool := (List.ofFn v).flatMap encRat

/-- A square matrix: dimension, then rows. -/
def encMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  encNat n ++ (List.ofFn fun i => encVec (B i)).flatten

/-- Encoding of `n` vectors of `ℚ^n` (an answer to SIVP). -/
def encVecs {n : ℕ} (v : Fin n → Fin n → ℚ) : List Bool := (List.ofFn fun i => encVec (v i)).flatten

/-- The paper's "bit length" (number of bits of the binary encoding), for numbers and matrices. -/
def bitLenNat (n : ℕ) : ℕ := Nat.size n
def bitLenInt (z : ℤ) : ℕ := Nat.size z.natAbs + 1
def bitLenRat (q : ℚ) : ℕ := bitLenInt q.num + bitLenNat q.den
def bitLenMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℕ := ∑ i, ∑ j, bitLenRat (B i j)

/-- Euclidean norm. -/
noncomputable def euclid {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-! ## 1. Lattices, duals, SIVP -/

def ratMatR {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ := B.map (fun q => (q : ℝ))

/-- `L = B ℤ^n` as a subset of `ℝ^n`. -/
def latticeSet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  {x | ∃ z : Fin n → ℤ, x = (ratMatR B).mulVec (fun i => (z i : ℝ))}

/-- `L* = {w ∈ span L : ⟨w, x⟩ ∈ ℤ for all x ∈ L}`. -/
def dualSet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  {w | w ∈ Submodule.span ℝ (latticeSet B) ∧ ∀ x ∈ latticeSet B, ∃ z : ℤ, w ⬝ᵥ x = z}

/-- `λ_n(L)` for a set `L ⊆ ℝ^n` (meant for lattices of rank `n`). -/
noncomputable def lambdaN {n : ℕ} (L : Set (Fin n → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → Fin n → ℝ, LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧ euclid (v i) ≤ r}

/-- `v` is a solution of `SIVP_γ` for the lattice `L`: `n` linearly independent vectors of `L` of norm at most
`γ λ_n(L)`. -/
def IsSIVPSol {n : ℕ} (L : Set (Fin n → ℝ)) (γ : ℝ) (v : Fin n → Fin n → ℝ) : Prop :=
  LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧ euclid (v i) ≤ γ * lambdaN L

/-- The `q`-ary lattice `Λ⊥(A) = {z ∈ ℤ^N : A z = 0 in ℤ_q^k}` as a subset of `ℝ^N`. -/
def qaryLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) : Set (Fin N → ℝ) :=
  {x | ∃ z : Fin N → ℤ, (∀ i, x i = (z i : ℝ)) ∧ A.mulVec (fun i => (z i : ZMod q)) = 0}

/-! ## 2. The circuit model (Section 2.1) -/

/-- A gate set: finitely many gates, each with an arity and a matrix.  The matrix of a gate of arity `a` is
given as a function of two bit lists (only used on lists of length `a`); entry `mat g y x` is the amplitude of
going from basis state `x` to basis state `y`.  `inv g` is the inverse gate. -/
structure GateSet where
  G : Type
  [fintypeG : Fintype G]
  [decG : DecidableEq G]
  arity : G → ℕ
  mat : G → List Bool → List Bool → ℂ
  inv : G → G

attribute [instance] GateSet.fintypeG GateSet.decG

/-- Embedding of a gate of the set on `r` qubits at positions `ps`. -/
noncomputable def embedGate (GS : GateSet) (r : ℕ) (g : GS.G) (ps : List (Fin r)) :
    Matrix (Fin r → Bool) (Fin r → Bool) ℂ :=
  Matrix.of fun y x => if ∀ i, i ∉ ps → y i = x i then GS.mat g (ps.map y) (ps.map x) else 0

/-- The gate set conditions of Section 2.1: finite (field), unitary gates, containing Hadamard, NOT, CNOT,
Toffoli and the inverse of every gate (`inv`), universal on some fixed number `r ≥ 2` of qubits up to global
phase, and matrix entries computable with error `2^{-j}` in time polynomial in `j` (input `j` in unary). -/
def GateSet.Admissible (GS : GateSet) : Prop :=
  (∀ g, (Matrix.of fun (x y : Fin (GS.arity g) → Bool) => GS.mat g (List.ofFn x) (List.ofFn y)) ∈
      Matrix.unitaryGroup (Fin (GS.arity g) → Bool) ℂ) ∧
  (∃ h, GS.arity h = 1 ∧ ∀ x y : Bool,
      GS.mat h [y] [x] = if x && y then -(1 / Real.sqrt 2 : ℝ) else (1 / Real.sqrt 2 : ℝ)) ∧
  (∃ g, GS.arity g = 1 ∧ ∀ x y : Bool, GS.mat g [y] [x] = if y = !x then 1 else 0) ∧
  (∃ g, GS.arity g = 2 ∧ ∀ a b a' b' : Bool,
      GS.mat g [a', b'] [a, b] = if a' = a ∧ b' = xor a b then 1 else 0) ∧
  (∃ g, GS.arity g = 3 ∧ ∀ a b c a' b' c' : Bool,
      GS.mat g [a', b', c'] [a, b, c] = if a' = a ∧ b' = b ∧ c' = xor c (a && b) then 1 else 0) ∧
  (∀ g, GS.arity (GS.inv g) = GS.arity g ∧ ∀ x y : List Bool, x.length = GS.arity g → y.length = GS.arity g →
      GS.mat (GS.inv g) x y = star (GS.mat g y x)) ∧
  (∃ r : ℕ, 2 ≤ r ∧ ∀ U ∈ Matrix.unitaryGroup (Fin r → Bool) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ζ • (U : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) ∈
        closure ((Submonoid.closure {M : Matrix (Fin r → Bool) (Fin r → Bool) ℂ |
          ∃ (g : GS.G) (ps : List (Fin r)), ps.Nodup ∧ ps.length = GS.arity g ∧ M = embedGate GS r g ps} :
            Submonoid (Matrix (Fin r → Bool) (Fin r → Bool) ℂ)) : Set (Matrix (Fin r → Bool) (Fin r → Bool) ℂ))) ∧
  (∀ g (x y : List Bool), x.length = GS.arity g → y.length = GS.arity g →
      ∃ ap : ℕ → ℚ × ℚ, (∀ j : ℕ, ‖GS.mat g y x - (((ap j).1 : ℚ) : ℂ) - (((ap j).2 : ℚ) : ℂ) * Complex.I‖ ≤
          (2 : ℝ) ^ (-(j : ℝ))) ∧
        Nonempty (Turing.TM2ComputableInPolyTime (fun j : ℕ => List.replicate j true)
          (fun r : ℚ × ℚ => encRat r.1 ++ encRat r.2) ap))

/-- Instructions of a circuit: a gate on given qubits (all qubits are numbered by naturals), or a
measurement of a single qubit in the computational basis. -/
inductive Instr (GS : GateSet) where
  | gate (g : GS.G) (qs : List ℕ)
  | measure (q : ℕ)

/-- A circuit without quantum advice, over `nQ` qubits `0, …, nQ-1` that all start in `|0⟩` except the input
register, which is qubits `[0, nIn)` and holds the input bit string; the output register is the qubits
`[nIn, nIn + nOut)`. -/
structure Circuit (GS : GateSet) where
  nQ : ℕ
  nIn : ℕ
  nOut : ℕ
  instrs : List (Instr GS)

/-- Size = number of qubits, gates and measurements (the final measurement of the output register is free). -/
def Circuit.size {GS : GateSet} (D : Circuit GS) : ℕ := D.nQ + D.instrs.length

/-- Position `i` of gate `g` is a control: the gate never changes the value on that wire. -/
def IsCtrlPos (GS : GateSet) (g : GS.G) (i : ℕ) : Prop :=
  ∀ x y : List Bool, x.length = GS.arity g → y.length = GS.arity g → GS.mat g y x ≠ 0 → y[i]? = x[i]?

def UsesOnlyAsControl {GS : GateSet} (q : ℕ) : Instr GS → Prop
  | Instr.gate g qs => ∀ i, qs[i]? = some q → IsCtrlPos GS g i
  | Instr.measure q' => q' ≠ q

/-- Well-formedness: gates get distinct existing qubits (as many as their arity), the registers fit, the input
register is used only as a control, a measured qubit is afterwards used only as a control. -/
def Circuit.WellFormed {GS : GateSet} (D : Circuit GS) : Prop :=
  D.nIn + D.nOut ≤ D.nQ ∧
  (∀ ins ∈ D.instrs, match ins with
    | Instr.gate g qs => qs.length = GS.arity g ∧ qs.Nodup ∧ ∀ q ∈ qs, q < D.nQ
    | Instr.measure q => q < D.nQ) ∧
  (∀ ins ∈ D.instrs, ∀ q < D.nIn, UsesOnlyAsControl q ins) ∧
  (∀ pre q post, D.instrs = pre ++ Instr.measure q :: post → ∀ ins ∈ post, UsesOnlyAsControl q ins)

/-- Quantum states: finitely supported amplitudes on basis states, a basis state being the finite set of qubits
that are in `|1⟩`.  States are not normalised: after a measurement the branch keeps its Born weight. -/
abbrev QState := Finset ℕ →₀ ℂ

noncomputable def QState.weight (ψ : QState) : ℝ := ψ.sum fun _ c => Complex.normSq c

noncomputable def project (q : ℕ) (b : Bool) (ψ : QState) : QState :=
  ψ.filter (fun S => decide (q ∈ S) = b)

def setPattern (S : Finset ℕ) (ps : List ℕ) (y : List Bool) : Finset ℕ :=
  S.filter (fun p => p ∉ ps) ∪ ((ps.zip y).filterMap fun t => if t.2 then some t.1 else none).toFinset

/-- Apply gate `g` on the qubits `ps` (in this order). -/
noncomputable def applyGate (GS : GateSet) (g : GS.G) (ps : List ℕ) (ψ : QState) : QState :=
  ψ.sum fun S c => ∑ y : Fin (GS.arity g) → Bool,
    (c * GS.mat g (List.ofFn y) (ps.map fun p => decide (p ∈ S))) • Finsupp.single (setPattern S ps (List.ofFn y)) (1 : ℂ)

/-- Run the instructions on a state with a given list of measurement outcomes, which must be consumed exactly. -/
noncomputable def runInstrs {GS : GateSet} : List (Instr GS) → QState → List Bool → Option QState
  | [], ψ, o => if o = [] then some ψ else none
  | Instr.gate g qs :: rest, ψ, o => runInstrs rest (applyGate GS g qs ψ) o
  | Instr.measure _ :: _, _, [] => none
  | Instr.measure q :: rest, ψ, b :: o => runInstrs rest (project q b ψ) o

def Circuit.numMeas {GS : GateSet} (D : Circuit GS) : ℕ :=
  D.instrs.countP fun i => match i with | Instr.measure _ => true | _ => false

noncomputable def Circuit.inputState {GS : GateSet} (D : Circuit GS) (x : List Bool) : QState :=
  Finsupp.single ((Finset.range D.nIn).filter fun i => x.getD i false) 1

noncomputable def Circuit.projectOut {GS : GateSet} (D : Circuit GS) (y : List Bool) (ψ : QState) : QState :=
  ((List.range D.nOut).zip y).foldr (fun t ψ => project (D.nIn + t.1) t.2 ψ) ψ

/-- Probability that a run of `D` on input `x` outputs `y` (measurements are really performed; the output
register is measured at the end). -/
noncomputable def Circuit.probOut {GS : GateSet} (D : Circuit GS) (x y : List Bool) : ℝ :=
  ∑ o : Fin D.numMeas → Bool,
    match runInstrs D.instrs (D.inputState x) (List.ofFn o) with
    | none => 0
    | some ψ => (D.projectOut y ψ).weight

/-- The coherent call: `D°` (`D` without its measurements) or its inverse, on the qubits `off, off+1, …`.
The inverse is the reversed list of the inverse gates. -/
noncomputable def Circuit.applyCall {GS : GateSet} (D : Circuit GS) (off : ℕ) (inv : Bool) (ψ : QState) : QState :=
  let gs : List (GS.G × List ℕ) := D.instrs.filterMap fun i => match i with
    | Instr.gate g qs => some (g, qs.map (· + off))
    | Instr.measure _ => none
  if inv then gs.reverse.foldl (fun ψ t => applyGate GS (GS.inv t.1) t.2 ψ) ψ
  else gs.foldl (fun ψ t => applyGate GS t.1 t.2 ψ) ψ

/-! ## 3. Quantum algorithms: classical control with quantum instructions -/

/-- Actions of the classical finite control: move the head, write a cell, move the qubit pointer, apply a
gate of the set to the qubits at the pointer, measure the qubit at the pointer (the outcome is written at
the head), or make one coherent call (`D°` or its inverse) on the qubits starting at the pointer. -/
inductive Act (GS : GateSet) where
  | right | left | write (a : Option Bool) | qUp | qDown
  | gate (g : GS.G) | measure | call (inv : Bool)

/-- A quantum algorithm: a finite-control Turing machine on a bi-infinite tape with alphabet `Option Bool`
(`none` is blank), extended with the quantum actions.  It sees the given circuit `D` only through `call`. -/
structure Machine (GS : GateSet) where
  Λ : Type
  [fin : Fintype Λ]
  init : Λ
  trans : Λ → Option Bool → Option (Act GS × Λ)

/-- A snapshot of a run: control state, head, tape, qubit pointer, (unnormalised) quantum state, the list of
measurement outcomes still to be used, time spent and coherent calls made. -/
structure Snap {GS : GateSet} (M : Machine GS) where
  ctl : M.Λ
  head : ℤ
  tape : ℤ → Option Bool
  qp : ℕ
  ψ : QState
  outs : List Bool
  time : ℕ
  calls : ℕ

/-- One step.  Each action costs one step, except `call`, which costs `1 + size D` (the copy of `D°` is
written into the circuit being generated).  `none` if halted or if a measurement needs an outcome that is not
in `outs`. -/
noncomputable def Machine.step {GS : GateSet} (M : Machine GS) (D : Circuit GS) (s : Snap M) : Option (Snap M) :=
  match M.trans s.ctl (s.tape s.head) with
  | none => none
  | some (a, l) =>
    match a with
    | Act.right => some { s with ctl := l, head := s.head + 1, time := s.time + 1 }
    | Act.left => some { s with ctl := l, head := s.head - 1, time := s.time + 1 }
    | Act.write c => some { s with ctl := l, tape := Function.update s.tape s.head c, time := s.time + 1 }
    | Act.qUp => some { s with ctl := l, qp := s.qp + 1, time := s.time + 1 }
    | Act.qDown => some { s with ctl := l, qp := s.qp - 1, time := s.time + 1 }
    | Act.gate g => some { s with ctl := l, ψ := applyGate GS g ((List.range (GS.arity g)).map (s.qp + ·)) s.ψ, time := s.time + 1 }
    | Act.measure =>
      match s.outs with
      | [] => none
      | b :: r => some { s with ctl := l, tape := Function.update s.tape s.head (some b), ψ := project s.qp b s.ψ, outs := r, time := s.time + 1 }
    | Act.call inv => some { s with ctl := l, ψ := D.applyCall s.qp inv s.ψ, time := s.time + 1 + D.size, calls := s.calls + 1 }

/-- Initial snapshot on input string `w` (written from cell 0), all qubits in `|0⟩`, no advice, and the
measurement outcomes `l`. -/
noncomputable def Machine.initSnap {GS : GateSet} (M : Machine GS) (w l : List Bool) : Snap M where
  ctl := M.init
  head := 0
  tape := fun i => if 0 ≤ i ∧ i < w.length then some (w.getD i.toNat false) else none
  qp := 0
  ψ := Finsupp.single ∅ 1
  outs := l
  time := 0
  calls := 0

def Machine.Halted {GS : GateSet} (M : Machine GS) (s : Snap M) : Prop := M.trans s.ctl (s.tape s.head) = none

open Classical in
/-- Output: the bits from the head to the right up to the first blank. -/
noncomputable def Machine.output {GS : GateSet} {M : Machine GS} (s : Snap M) : List Bool :=
  if h : ∃ n : ℕ, s.tape (s.head + n) = none then
    (List.range (Nat.find h)).map fun i => (s.tape (s.head + i)).getD false
  else []

/-- Reachability of snapshots. -/
def Machine.Reach {GS : GateSet} (M : Machine GS) (D : Circuit GS) : Snap M → Snap M → Prop :=
  Relation.ReflTransGen fun a b => M.step D a = some b

open Classical in
/-- Probability that the algorithm, run with `D` on input `w`, halts with an output satisfying `P`. -/
noncomputable def Machine.prob {GS : GateSet} (M : Machine GS) (D : Circuit GS) (w : List Bool)
    (P : List Bool → Prop) : ℝ≥0∞ :=
  ∑' l : List Bool, ∑' s : Snap M,
    if M.Reach D (M.initSnap w l) s ∧ M.Halted s ∧ s.outs = [] ∧ P (Machine.output s)
    then ENNReal.ofReal s.ψ.weight else 0

/-- A property of all snapshots reachable in some run (for every list of outcomes, including those of
probability zero). -/
def Machine.AllRuns {GS : GateSet} (M : Machine GS) (D : Circuit GS) (w : List Bool) (P : Snap M → Prop) : Prop :=
  ∀ l s, M.Reach D (M.initSnap w l) s → P s

/-! ## 4. Gaussian noise, distinguishers with p bits of precision (Theorem A) -/

/-- The continuous Gaussian `ν_s` of width `s` on `ℝ^n`: independent coordinates of variance `s²/(2π)`
(density `s^{-n} ρ_s`). -/
noncomputable def nuWidth (n : ℕ) (s2 : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (s2 / (2 * Real.pi)).toNNReal

/-- Round to the nearest multiple of `2^{-p}` (ties upward), reduced modulo 1, as an element of `ℤ/2^p`. -/
noncomputable def gridRound (p : ℕ) (y : ℝ) : ZMod (2 ^ p) := ((⌊(2 : ℝ) ^ p * y + 1 / 2⌋ : ℤ) : ZMod (2 ^ p))

def gridBits (n p : ℕ) (g : Fin n → ZMod (2 ^ p)) : List Bool :=
  (List.ofFn g).flatMap fun c => (List.range p).map fun i => c.val.testBit i

/-- A distinguisher with `p` bits of precision for `L = B ℤ^n`: a well-formed circuit without advice with
`n p` input qubits and one output qubit. -/
def Circuit.IsGridDist {GS : GateSet} (D : Circuit GS) (n p : ℕ) : Prop :=
  D.WellFormed ∧ D.nIn = n * p ∧ D.nOut = 1

/-- Advantage at width `τ` (`τ² = τ2`): difference of acceptance probabilities at the rounded `B⁻¹ z`,
`z ∼ ν_τ`, and at a uniform grid point. -/
noncomputable def advantageAt {GS : GateSet} {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) (τ2 : ℝ)
    (D : Circuit GS) : ℝ :=
  |∑ g : Fin n → ZMod (2 ^ p), D.probOut (gridBits n p g) [true] *
      ((nuWidth n τ2 {z | ∀ i, gridRound p (((ratMatR B)⁻¹ *ᵥ z) i) = g i}).toReal - 1 / ((2 : ℝ) ^ p) ^ n)|

/-- The input of the algorithm of Theorem A: `(B, τ², δ, p)` and the number of qubits of `D`. -/
def inputA {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (p nQ : ℕ) : List Bool :=
  encMat B ++ encRat τ2 ++ encRat δ ++ encNat p ++ encNat nQ

/-! ## 5. LWE (Definition 3.1) -/

/-- The noise distribution `ν_ς` on `ℝ` (before reduction mod 1). -/
noncomputable def noiseMeasure (α : ℝ) : Measure ℝ := gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal

/-- Truncation to `d` binary digits, as the integer `⌊2^d · frac x⌋ ∈ [0, 2^d)`. -/
noncomputable def lweTrunc (d : ℕ) (x : ℝ) : ℕ := ⌊(2 : ℝ) ^ d * Int.fract x⌋₊

/-- Probability (mass) of the sample `(a, j/2^d)` given the secret `s`: `a` uniform, `b = ⟨a,s⟩/q + e mod 1`,
`e ∼ ν_ς`, then truncated to `d` binary digits. -/
noncomputable def lweSampleWeight (k q d : ℕ) [NeZero q] (α : ℝ) (s a : Fin k → ZMod q) (j : Fin (2 ^ d)) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) ^ k)⁻¹ * noiseMeasure α {e | lweTrunc d ((((a ⬝ᵥ s).val : ℕ) : ℝ) / q + e) = j}

noncomputable def lweInstWeight (k m q d : ℕ) [NeZero q] (α : ℝ) (s : Fin k → ZMod q)
    (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) : ℝ≥0∞ :=
  ∏ i, lweSampleWeight k q d α s (inst i).1 (inst i).2

noncomputable def unifInstWeight (k m q d : ℕ) [NeZero q]
    (_inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) : ℝ≥0∞ :=
  ∏ _i : Fin m, ((q : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ d)⁻¹

def bitsLE (ℓ v : ℕ) : List Bool := (List.range ℓ).map fun i => v.testBit i
def bitsMSB (d v : ℕ) : List Bool := (List.range d).map fun t => v.testBit (d - 1 - t)

/-- The input register of a solver/distinguisher: for each sample, the `k` coordinates of `a_i` on `ℓq` bits
each, then the `d` binary digits of the truncated `b_i`. -/
def encInst {k m q d : ℕ} (ℓq : ℕ) [NeZero q] (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) : List Bool :=
  (List.ofFn fun i => (List.ofFn (inst i).1).flatMap (fun x => bitsLE ℓq x.val) ++ bitsMSB d (inst i).2.val).flatten

def secretBits {k q : ℕ} (ℓq : ℕ) [NeZero q] (s : Fin k → ZMod q) : List Bool :=
  (List.ofFn s).flatMap fun x => bitsLE ℓq x.val

/-- Success probability of a circuit as a solver: secret uniform, instance of `LWE_{k,m,q,α}`. -/
noncomputable def solverSuccess {GS : GateSet} (k m q ℓq d : ℕ) [NeZero q] (α : ℝ) (D : Circuit GS) : ℝ≥0∞ :=
  ∑ s : Fin k → ZMod q, ((q : ℝ≥0∞) ^ k)⁻¹ * ∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d),
    lweInstWeight k m q d α s inst * ENNReal.ofReal (D.probOut (encInst ℓq inst) (secretBits ℓq s))

/-- A `δ`-solver for `LWE_{k,m,q,α}` (circuit without advice), the numbers `b_i` read to `d` digits. -/
def IsLWESolver {GS : GateSet} (k m q ℓq d : ℕ) [NeZero q] (α δ : ℝ) (D : Circuit GS) : Prop :=
  D.WellFormed ∧ D.nIn = m * (k * ℓq + d) ∧ D.nOut = k * ℓq ∧ ENNReal.ofReal δ ≤ solverSuccess k m q ℓq d α D

noncomputable def accLWE {GS : GateSet} (k m q ℓq d : ℕ) [NeZero q] (α : ℝ) (D : Circuit GS) : ℝ :=
  (∑ s : Fin k → ZMod q, ((q : ℝ≥0∞) ^ k)⁻¹ * ∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d),
    lweInstWeight k m q d α s inst * ENNReal.ofReal (D.probOut (encInst ℓq inst) [true])).toReal

noncomputable def accUnif {GS : GateSet} (k m q ℓq d : ℕ) [NeZero q] (D : Circuit GS) : ℝ :=
  (∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d), unifInstWeight k m q d inst *
    ENNReal.ofReal (D.probOut (encInst ℓq inst) [true])).toReal

/-- A `δ`-distinguisher: one output bit, advantage `|acc(LWE) - acc(uniform)| ≥ δ`. -/
def IsLWEDist {GS : GateSet} (k m q ℓq d : ℕ) [NeZero q] (α δ : ℝ) (D : Circuit GS) : Prop :=
  D.WellFormed ∧ D.nIn = m * (k * ℓq + d) ∧ D.nOut = 1 ∧
    δ ≤ |accLWE k m q ℓq d α D - accUnif k m q ℓq d D|

/-- Input of the algorithm of Theorem B: `k, m, ℓq, d`, `α`, `δ`, the basis `B`, the bit saying solver or
distinguisher, and the number of qubits of the circuit. -/
def inputB {n : ℕ} (k m ℓq d : ℕ) (α δ : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (isSolver : Bool) (nQ : ℕ) : List Bool :=
  encNat k ++ encNat m ++ encNat ℓq ++ encNat d ++ encRat α ++ encRat δ ++ encMat B ++ [isSolver] ++ encNat nQ

/-! ## 6. The claims -/

/-- Theorem A. -/
theorem reading_thm_A (GS : GateSet) (hGS : GS.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : Machine GS, ∃ c : ℕ,
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (p : ℕ) (D : Circuit GS),
        1 ≤ n → B.det ≠ 0 → 0 < τ2 → 0 < δ → δ ≤ 1 → 1 ≤ p → D.IsGridDist n p →
        let w := inputA B τ2 δ p D.nQ
        (((δ : ℝ) ≤ advantageAt B p (τ2 : ℝ) D) →
          (1 / 2 : ℝ≥0∞) ≤ M.prob D w (fun out => ∃ d : Fin n → ℚ, out = encVec d ∧
            (fun i => (d i : ℝ)) ∈ dualSet B ∧ (fun i => (d i : ℝ)) ≠ 0 ∧
            euclid (fun i => (d i : ℝ)) ≤
              C * Real.sqrt n * Real.logb 2 (2 * n / (δ : ℝ)) / Real.sqrt (τ2 : ℝ))) ∧
        M.AllRuns D w (fun s =>
          (s.calls : ℝ) ≤ C * (n : ℝ) ^ 7 * (δ : ℝ)⁻¹ * (Real.logb 2 (2 * n / (δ : ℝ))) ^ 3 ∧
          (s.time : ℝ) ≤ (δ : ℝ)⁻¹ * D.size *
            (c * ((n + p + bitLenMat B + bitLenRat τ2 + bitLenRat δ : ℕ) : ℝ) ^ c)) := by
  sorry

/-- Theorem B. -/
theorem reading_thm_B (GS : GateSet) (hGS : GS.Admissible) (ξ : ℝ) (hξ : 1 ≤ ξ ∧ ξ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : Machine GS, ∃ c : ℕ,
      ∀ (k m n ℓq d : ℕ) (α δ : ℚ),
        1 ≤ k → 1 ≤ m → 2 ≤ n → 1 ≤ ℓq → 0 < α → α < 1 → 0 < δ → δ ≤ 1 →
        let ℓδ : ℝ := Real.log (n * m / (δ : ℝ))
        let Qc : ℝ := C * (n : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt (ℓδ * Real.log n)
        Qc ≤ (α : ℝ) * (2 : ℝ) ^ ℓq →
        (n : ℝ) ≤ ξ * (k * ℓq / Real.logb 2 (Qc / (α : ℝ)) - C * Real.sqrt n) →
        ∀ (isSolver : Bool) (D : Circuit GS),
          (isSolver = true → IsLWESolver k m (2 ^ ℓq) ℓq d (α : ℝ) (δ : ℝ) D) →
          (isSolver = false → IsLWEDist k m (2 ^ ℓq) ℓq d (α : ℝ) (δ : ℝ) D) →
          ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
            let γ : ℝ := C * (n : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt ℓδ * (α : ℝ) ^ (-(1 / 2 : ℝ))
            let w := inputB k m ℓq d α δ B isSolver D.nQ
            ENNReal.ofReal (1 - (2 : ℝ) ^ (-(n : ℝ))) ≤
              M.prob D w (fun out => ∃ v : Fin n → Fin n → ℚ, out = encVecs v ∧
                IsSIVPSol (latticeSet B) γ (fun i j => (v i j : ℝ))) ∧
            M.AllRuns D w (fun s => (s.time : ℝ) ≤
              c * ((n : ℝ) + m + (δ : ℝ)⁻¹ + ℓq + D.size + bitLenMat B + bitLenRat α + bitLenRat δ) ^ c) := by
  sorry

/-- Input of the algorithm of Theorem C: `q, k, N, d`, `A` (entries as naturals), the truncated `b_i` (as
integers `j_i`, `b_i = j_i/2^d`) and `z_1, …, z_N`. -/
def inputC {k N q : ℕ} (d : ℕ) (A : Matrix (Fin k) (Fin N) (ZMod q)) (b : Fin N → ℕ) (z : Fin N → Fin N → ℤ) : List Bool :=
  encNat q ++ encNat k ++ encNat N ++ encNat d ++
    (List.ofFn fun r => (List.ofFn fun j => encNat (A r j).val).flatten).flatten ++
    (List.ofFn fun j => encNat (b j)).flatten ++
    (List.ofFn fun i => (List.ofFn fun j => encInt (z i j)).flatten).flatten

def secretEnc {k q : ℕ} (s : Fin k → ZMod q) : List Bool := (List.ofFn s).flatMap fun x => encNat x.val

/-- Theorem C. -/
theorem reading_thm_C :
    ∃ C : ℝ, 0 < C ∧ ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) ∧
      ∀ (N k q : ℕ) [NeZero q],
        C ≤ N → 1 ≤ k → (k : ℝ) ≤ 3 / 4 * N → 2 ≤ q →
        C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N) → Real.logb 2 q ≤ (2 : ℝ) ^ N →
        ∀ (α γ ε : ℝ), 0 < α → 1 ≤ γ → 0 < ε → ε < 1 →
        1 / α ≥ C * γ * Real.sqrt (N * Real.log (N / ε)) * (q : ℝ) ^ ((k : ℝ) / N) →
        ∀ (s : Fin k → ZMod q) (d : ℕ), Real.logb 2 (C * N / α) ≤ d →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ),
          Measurable a → Measurable e → Measurable z →
          -- columns `a_i` uniform, errors i.i.d. `ν_α`, independent of `A`
          (∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
            P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
              (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => noiseMeasure α) S) →
          -- `z_1, …, z_N` is (almost surely) a solution of `SIVP_γ` for `Λ⊥(A)`
          (∀ᵐ ω ∂P, IsSIVPSol (qaryLattice (Matrix.of fun r j => a ω j r)) γ (fun i j => ((z ω i j : ℤ) : ℝ))) →
          -- `z` is conditionally independent of the errors given `A`
          (∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)),
            MeasurableSet S →
            P (a ⁻¹' {a0} ∩ z ⁻¹' T ∩ e ⁻¹' S) * P (a ⁻¹' {a0}) =
              P (a ⁻¹' {a0} ∩ z ⁻¹' T) * P (a ⁻¹' {a0} ∩ e ⁻¹' S)) →
          P {ω | f (inputC d (Matrix.of fun r j => a ω j r)
                  (fun j => lweTrunc d ((((a ω j ⬝ᵥ s).val : ℕ) : ℝ) / q + e ω j)) (z ω)) ≠ secretEnc s} ≤
            ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := by
  sorry

end ReaderLat3B

/-
COMMENT BLOCK (ambiguities and choices)

Everything below was read from the PDF pages (excerpt pages 5-20); the text extraction was used only to search.

1. Circuit model (Section 2.1).  `GateSet`: a finite type of gates (Fintype field), each with arity and a
   matrix given as a function on bit lists.  `GateSet.Admissible` demands: unitary gates; Hadamard, NOT, CNOT,
   Toffoli present with their matrices; closed under inverses via a field `inv`; universal up to global phase on
   some r >= 2 qubits (closure of the monoid generated by embedded gates, in the matrix topology); every entry
   approximable to 2^-j by a rational pair computed by a Mathlib `TM2ComputableInPolyTime` machine with j in unary.
   Theorems quantify over EVERY admissible gate set ("fixed gate set" read as arbitrary but fixed; the constants and
   the algorithm may depend on it).  A finite gate set is forced (Fintype), no exact arbitrary unitaries.
   `Circuit`: qubits 0..nQ-1, input register = first nIn qubits (a classical bit string used only as control,
   enforced semantically: every gate using an input qubit must act diagonally on that wire), output register = the
   next nOut qubits (a convention; any circuit can be relabelled), instructions = gates and single-qubit
   measurements.  Size = nQ + number of gates and measurements (output-register final measurement is free), as in
   the paper.  Measured qubits afterwards only used as controls (semantic IsCtrlPos).  Circuits have no quantum
   advice: the claims are only about circuits without advice, so advice is not modelled (a version with advice would
   be stronger for the adversary; it is excluded).  Circuit runs are real runs with Born-rule measurements
   (`probOut`), NOT through D°; the link D° <-> D is only what the unitary `applyCall` does, matching the paper's
   remark (deferred measurement), which is therefore not assumed but a consequence one would have to prove.
   Quantum states are unnormalised finitely supported vectors on sets of |1>-qubits; a measurement branch keeps its
   Born weight, so probabilities are norm-squares and nothing can be post-selected (the sum over all outcome
   lists is what defines probabilities).

2. Quantum algorithms and coherent calls.  `Machine`: a classical finite-control Turing machine (alphabet
   Option Bool, bi-infinite tape, deterministic) plus a qubit pointer; actions: move, write, move pointer, apply a
   gate of the set to the arity-many qubits at the pointer, measure the pointer qubit (outcome written to the
   head cell), `call inv`: apply D° or its inverse to the nQ qubits at the pointer.  There is no other randomness
   (coins are H-gate + measurement, as in the proof of Fact 2.2).  The algorithm sees D only through `call`
   (black box, "depends on D only through these copies and the number of qubits") and through the number nQ of
   qubits of D, which is written on the input tape.  It cannot read D's size or gates.  A "quantum algorithm
   that makes Q coherent calls" = in EVERY run (every outcome list, also probability zero) at most Q `call`s are
   executed.  Calling the circuit non-coherently (running it) is not an action, since theorems B uses coherent
   calls only and Theorem A bounds coherent calls; this is not weaker than the paper for these claims.
   Time: every action costs 1, and `call` costs 1 + size D (a copy of D° is written into the generated circuit),
   which makes "size of D times polynomial" meaningful; the paper counts one step per preparing qubit, reading,
   writing, applying gate or measurement; qubits are all available in |0> from the start, but touching qubit i with
   single-step pointer moves costs about i steps, and a call touches nQ qubits at cost size D >= nQ, so there is no
   free qubit supply beyond what the circuit-size term pays.  Gates act on consecutive qubits at the pointer only
   (polynomial overhead for arbitrary addressing; this only makes upper bounds harder).  `Act.qDown` at 0 stays at 0
   (ℕ subtraction; harmless, deterministic).  Time is worst case over all runs, as is the call count; the paper says "at most".
   Probability = sum over outcome lists consumed exactly by a run that halts, with Born weight (ENNReal tsum, so no
   junk from non-summability); prefix-free by determinism of the classical part.  Output = bit string read from the
   head to the first blank when halted; answers are compared with canonical encodings (`encVec`, `encVecs`,
   `secretEnc`), so the algorithm must output the canonical encoding (rationals in lowest terms).

3. Input encoding.  Self-delimiting prefix code `encNat` (bits doubled, terminator 01), `encInt` (sign bit), `encRat`
   (num, den), matrices (dimension then rows).  The "bit length" used in the polynomial bounds is `bitLen*` (number
   of binary digits, +1 for signs); the encoding length is within a constant factor of the sum of bit lengths
   plus the number of entries, so the polynomial c*(...)^c absorbs the difference.  Theorem A input: (B, τ², δ, p, nQ);
   Theorem B input: (k, m, ℓq, d, α, δ, B, solver bit, nQ) -- k, m, ℓq, d, the digits count and the solver/distinguisher
   bit are given as in Definition 3.1(b); Theorem C: (q, k, N, d, A, truncated b_i as integers, z_i).

4. Quantifier order.  Theorem A: for every gate set, ∃ C>0, ∃ algorithm, ∃ degree c (polynomial c*x^c, chosen
   before the instance and D), ∀ B, τ², δ, p, D.  The success part (prob >= 1/2, norm bound) is under "advantage >= δ"; the
   two bounds (calls, time) are for every distinguisher with p bits of precision, with NO advantage hypothesis
   ("regardless of its advantage") -- they still need D to be a well-formed circuit with n p inputs and 1 output.
   Time bound: δ⁻¹ * size D * poly(n, p, bitlen(B, τ², δ)).  The paper's "bit length of (B,τ²,δ)" is the sum of the three
   bit lengths.  Theorem B: ∀ ξ ∈ [1,2) ∃ C ∃ algorithm ∃ c (the polynomial depends on ξ, as "for fixed ξ"),
   ∀ parameters, ∀ solver/distinguisher D, ∀ instance B (worst case: the algorithm must succeed with probability
   >= 1-2^-n on every B, the probability over the algorithm's own measurements only).  The time bound is read under the
   same hypotheses (including D being a δ-solver/distinguisher), as the paper does not claim it for all circuits in B.
   The polynomial is in n, m, 1/δ, ℓq, size D, bit lengths of B, α, δ (k is not listed in the paper; k ℓq <= size D anyway
   since the input register has m k ℓq qubits).  The same constant C occurs in Q, in the bound on n and in γ.
   Theorem C: ∃ C, ∃ f deterministic polynomial-time (Mathlib's `TM2ComputableInPolyTime`, input/output the bit
   strings themselves) ; ∀ parameters, ∀ secret s (arbitrary, fixed), ∀ probability space with random variables.
   The algorithm is deterministic because the paper only mentions randomness over the instance and z; a randomised
   algorithm would add coins to the probability.  The algorithm is NOT given α, γ, ε (they are reals not declared
   rational; Babai rounding does not need them); if the paper intended it to receive rational approximations this
   reading is stronger.  Failure probability P{f(...) ≠ s} ≤ ε + 2^(-N/8).

5. Probabilities / distributions.  `ν_s`: coordinates N(0, s²/(2π)) i.e. density s^{-n} ρ_s (Mathlib `gaussianReal`
   takes the variance).  LWE: a uniform in ZMod q^k, error e ~ ν_ς on ℝ, b = ⟨a,s⟩/q + e mod 1, truncated to d binary digits
   as ⌊2^d frac(·)⌋ (with ⟨a,s⟩ read as its representative in [0,q)); the instance law is exact (a finite sum of
   Gaussian measures of intervals), no sampling or discretisation of the noise.  Noise rate = ς = α.  A δ-solver succeeds
   with probability >= δ over uniform secret, instance and the circuit's measurements; a δ-distinguisher has
   advantage |acc(LWE with uniform secret) - acc(m uniform samples)| >= δ (uniform samples: a uniform, b uniform on the
   d-digit grid).  Advantage at width τ (Theorem A): grid point = coordinates of B⁻¹ z rounded to nearest multiple of 2^-p,
   ties upward, mod 1, with z ~ ν_τ, versus uniform grid point.
   Theorem C: "an instance of LWE_{k,N,q,α} with an arbitrary secret" = fixed s, A uniform, errors i.i.d. ν_α independent of A;
   "conditionally independent of the errors given A" = elementary conditional independence given each value of the
   (finite-valued) A, written in cross-multiplied form so that null events are harmless;  "let z be a solution"
   = almost surely a solution.  b_i truncated to d >= log2(C N/α) digits (d a natural number at least that real).

6. Real/ℕ details and junk values.  log = Real.logb 2 (log 2 base), ln = Real.log.  All logs, square roots and
   divisions occur at positive arguments under the hypotheses: log2(2n/δ) with δ ≤ 1 gives > 1; ℓδ = ln(nm/δ) with
   n >= 2 gives ≥ ln 2 > 0; ln n > 0; Qc/α: if Qc/α ≤ 1 then log(Qc/α) ≤ 0 and (kℓq / log(Qc/α)) is ≤ 0 or junk 0, so
   n ≤ ξ(... - C√n) is false and the claim is vacuous there, never easier; for N ≥ C (N≥1) ln(N/ε) > 0.  ℕ subtraction appears only in
   `bitsMSB` (d - 1 - t, t < d, no truncation) and in the pointer `qDown`.  Division by δ⁻¹ with δ>0.  rpow of positive bases only.
   The sizes q = 2^ℓq with ℓq >= 1 (Def. 3.1 needs q >= 2).  `1/α >= ...` is exactly the printed `1/α ≥ C γ √(N ln(N/ε)) q^{k/N}`.
   Constants C are positive (the paper's C denotes a positive constant); the C in Theorem C's hypotheses is the C of
   the existence statement.  Same C for `N ≥ C`, `q^{k/N} ≥ C√N`, `1/α ≥ …` and the number of digits log(CN/α).

7. Things not modelled and why harmless: advice; non-coherent runs of D by the algorithm (not needed by the claims);
   the finite-precision details of Appendix B; arbitrary qubit addressing (consecutive only); the paper's Fact 2.2 time
   accounting (we account time directly).  Possible reading errors flagged: (i) whether Theorem A's input includes nQ
   (here yes, as the paper allows dependence on the number of qubits); (ii) whether in Theorem B the numbers k,m,ℓq,d are
   given (yes: they define the circuit's input format; also given are α, δ since the paper's time bound is in their bit
   lengths).
-/
