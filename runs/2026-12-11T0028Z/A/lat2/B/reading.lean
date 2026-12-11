import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory
open Classical

namespace ReaderLat2B

/-! ## 0. Bit strings and codecs

Every instance, answer and algorithm input is a list of bits.  `Codec α` fixes a self-delimiting
binary encoding; bit lengths are lengths of these encodings. -/

/-- little-endian numeral of a bit list -/
def ofBitsLE (l : List Bool) : ℕ := l.foldr (fun b n => 2 * n + b.toNat) 0

/-- naturals: unary length of the binary numeral, a separator `false`, the numeral (little endian). -/
def encNat (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length true ++ false :: Nat.bits n

def decNat (l : List Bool) : Option (ℕ × List Bool) :=
  match l.dropWhile id with
  | false :: r =>
    if (l.takeWhile id).length ≤ r.length then
      some (ofBitsLE (r.take (l.takeWhile id).length), r.drop (l.takeWhile id).length)
    else none
  | _ => none

class Codec (α : Type) where
  enc : α → List Bool
  dec : List Bool → Option (α × List Bool)

instance : Codec ℕ := ⟨encNat, decNat⟩

instance : Codec Bool :=
  ⟨fun b => [b], fun l => match l with | b :: r => some (b, r) | [] => none⟩

instance : Codec ℤ :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs,
   fun l => match l with
     | s :: r => (decNat r).map fun p => (if s then -(p.1 : ℤ) else (p.1 : ℤ), p.2)
     | [] => none⟩

instance : Codec ℚ :=
  ⟨fun q => Codec.enc q.num ++ encNat q.den,
   fun l => match (Codec.dec l : Option (ℤ × List Bool)) with
     | some (a, r) => match decNat r with
       | some (b, r') => if b = 0 then none else some ((a : ℚ) / b, r')
       | none => none
     | none => none⟩

def decListAux {α : Type} (d : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, l => some ([], l)
  | k + 1, l => match d l with
    | none => none
    | some (a, r) => match decListAux d k r with
      | none => none
      | some (as, r') => some (a :: as, r')

instance {α : Type} [Codec α] : Codec (List α) :=
  ⟨fun xs => encNat xs.length ++ xs.flatMap Codec.enc,
   fun l => match decNat l with
     | some (k, r) => decListAux Codec.dec k r
     | none => none⟩

instance {α β : Type} [Codec α] [Codec β] : Codec (α × β) :=
  ⟨fun p => Codec.enc p.1 ++ Codec.enc p.2,
   fun l => match (Codec.dec l : Option (α × List Bool)) with
     | some (a, r) => match (Codec.dec r : Option (β × List Bool)) with
       | some (b, r') => some ((a, b), r')
       | none => none
     | none => none⟩

/-- bit length of the encoding -/
def bitLen {α : Type} [Codec α] (x : α) : ℕ := (Codec.enc x).length

/-! ## 1. Vectors, lattices, minima, dual, smoothing parameter, filtrations -/

abbrev Vec (n : ℕ) := Fin n → ℝ

def vdot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i
noncomputable def vnorm {n : ℕ} (x : Vec n) : ℝ := Real.sqrt (vdot x x)

/-- a rational list read as a real vector (positions beyond the list are 0; validity of the length is
checked separately wherever it matters). -/
def ratVec {n : ℕ} (l : List ℚ) : Vec n := fun i => ((l.getD i 0 : ℚ) : ℝ)

/-- the lattice `B ℤ^n` -/
def latt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Submodule ℤ (Vec n) :=
  Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => ((B i j : ℚ) : ℝ))

/-- list-of-columns presentation of a rational matrix, row by row (used for encodings) -/
def matList {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : List (List ℚ) :=
  List.ofFn fun i => List.ofFn fun j => B i j

def matListZ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => B i j

/-- `n` rational vectors in `ℚ^n` as a list of length `n` of lists of length `n` -/
def vecsValid (n : ℕ) (vs : List (List ℚ)) : Prop :=
  vs.length = n ∧ ∀ v ∈ vs, v.length = n

def vecsOf (n : ℕ) (vs : List (List ℚ)) : Fin n → Vec n := fun i => ratVec (vs.getD i [])

/-- successive minima `λ_i(L)`: least `r` with `dim span{x ∈ L : ‖x‖ ≤ r} ≥ i`. -/
noncomputable def succMin {n : ℕ} (L : Submodule ℤ (Vec n)) (i : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ i ≤ Module.finrank ℝ (Submodule.span ℝ {x : Vec n | x ∈ L ∧ vnorm x ≤ r})}

/-- dual lattice of a lattice, taken inside its real span -/
def dualIn {n : ℕ} (L : Submodule ℤ (Vec n)) : Set (Vec n) :=
  {w | w ∈ Submodule.span ℝ (L : Set (Vec n)) ∧ ∀ x ∈ L, ∃ z : ℤ, vdot w x = z}

/-- smoothing parameter: least `s > 0` with `ρ_{1/s}(Λ* \ 0) ≤ ε`, where `ρ_{1/s}(w) = exp(-π s² ‖w‖²)`. -/
noncomputable def eta {n : ℕ} (ε : ℝ) (L : Submodule ℤ (Vec n)) : ℝ :=
  sInf {s : ℝ | 0 < s ∧
    ∑' w : {w : Vec n // w ∈ dualIn L ∧ w ≠ 0},
      ENNReal.ofReal (Real.exp (-π * s ^ 2 * vnorm w.1 ^ 2)) ≤ ENNReal.ofReal ε}

/-- Definition 1.2: independent vectors of `L` approximating the filtration by minima within `γ`. -/
def ApproxFilt {n : ℕ} (L : Submodule ℤ (Vec n)) (v : Fin n → Vec n) (γ : ℝ) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
  ∀ x ∈ L, x ∈ Submodule.span ℝ {y : Vec n | ∃ i, v i = y ∧ vnorm (v i) ≤ γ * vnorm x}

/-- "`L' ⊆ span{v_i : ‖v_i‖ ≤ f(L')}` for every sublattice `L' ≠ {0}` of `L`", with independent `v_i ∈ L`. -/
def SmoothCover {n : ℕ} (L : Submodule ℤ (Vec n)) (v : Fin n → Vec n)
    (f : Submodule ℤ (Vec n) → ℝ) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
  ∀ L' : Submodule ℤ (Vec n), L' ≤ L → L' ≠ ⊥ →
    ∀ x ∈ L', x ∈ Submodule.span ℝ {y : Vec n | ∃ i, v i = y ∧ vnorm (v i) ≤ f L'}

/-- normalized determinant `nd(B ℤ^n) = |det B|^{1/n}` -/
noncomputable def nd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  |(B.map (Rat.cast : ℚ → ℝ)).det| ^ ((1 : ℝ) / n)

/-- `n` independent vectors of `L` of norm at most `γ λ_n(L)` -/
def SolvesSIVP {n : ℕ} (L : Submodule ℤ (Vec n)) (v : Fin n → Vec n) (γ : ℝ) : Prop :=
  LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧ vnorm (v i) ≤ γ * succMin L n

/-! ## 2. Quantum states, gates, gate sets -/

/-- a (finitely supported) pure state of an unbounded qubit memory: basis states are the finite sets of
qubits in state `1`; all other qubits are `|0⟩`. -/
abbrev QState := Finset ℕ →₀ ℂ

noncomputable def QState.normSq (ψ : QState) : ℝ := ∑ S ∈ ψ.support, ‖ψ S‖ ^ 2

structure Gate where
  k : ℕ
  mat : Matrix (Fin k → Bool) (Fin k → Bool) ℂ

def Gate.inv (g : Gate) : Gate := ⟨g.k, g.mat.conjTranspose⟩

def Gate.IsValid (g : Gate) : Prop := g.mat ∈ Matrix.unitaryGroup (Fin g.k → Bool) ℂ

/-- qubit position `p` of the gate is a pure control: the gate never changes its value. -/
def Gate.IsCtrl (g : Gate) (p : ℕ) : Prop :=
  ∀ h : p < g.k, ∀ x y, g.mat x y ≠ 0 → x ⟨p, h⟩ = y ⟨p, h⟩

noncomputable def hadamardGate : Gate :=
  ⟨1, fun x y => (1 / Real.sqrt 2 : ℝ) * (if x 0 = true ∧ y 0 = true then -1 else 1)⟩
def notGate : Gate := ⟨1, fun x y => if x 0 ≠ y 0 then 1 else 0⟩
def cnotGate : Gate :=
  ⟨2, fun x y => if x 0 = y 0 ∧ x 1 = xor (y 0) (y 1) then 1 else 0⟩
def toffoliGate : Gate :=
  ⟨3, fun x y => if x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = xor (y 2) (y 0 && y 1) then 1 else 0⟩

/-- `g` applied to the qubits `pos 0, …` inside a `K`-qubit register -/
def Gate.embed (K : ℕ) (g : Gate) (pos : Fin g.k → Fin K) :
    Matrix (Fin K → Bool) (Fin K → Bool) ℂ :=
  fun x y => if (∀ j, j ∉ Set.range pos → x j = y j) then g.mat (x ∘ pos) (y ∘ pos) else 0

/-- apply a `k`-qubit unitary at distinct qubit positions to a state -/
noncomputable def applyGate {k : ℕ} (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (pos : Fin k → ℕ)
    (ψ : QState) : QState :=
  ψ.sum fun S a =>
    ∑ y : Fin k → Bool,
      Finsupp.single
        ((S \ Finset.univ.image pos) ∪ (Finset.univ.filter (fun j => y j = true)).image pos)
        (a * U y (fun j => decide (pos j ∈ S)))

/-! ## 3. The machine: a finite program with bit-string stacks, coins, oracle queries, quantum memory

A machine is a finite list of instructions fixed before the input.  The input is the content of stack 0, the
output (on `halt`) is the content of stack 1.  Time = number of ticks: every instruction takes one tick, and
the instructions that touch bit strings or qubits take additional ticks equal to the bit length of what they
read or write (so no unbounded arithmetic and no free numbers); an oracle query takes one tick (Section 1.1).
Randomness: `coin` branches into two continuations of weight 1/2 each (amplitude `1/√2`); a measurement
branches by the Born rule (the post-measurement state is kept unnormalized, its squared norm is the weight). -/

inductive Instr
  | push (r : ℕ) (b : Bool)
  | pop (r : ℕ) (j0 j1 jE : ℕ)
  | jmp (j : ℕ)
  | coin (r : ℕ)
  | halt
  | query (rq ra rl : ℕ)
  | qalloc (r : ℕ)
  | qgate (g : ℕ) (rs : List ℕ)
  | qmeas (rq ro : ℕ)
  | advice (r : ℕ)

abbrev Machine := List Instr

/-- no quantum instruction: a classical probabilistic (oracle) algorithm -/
def Machine.IsClassical (M : Machine) : Prop :=
  ∀ i ∈ M, match i with
    | .qalloc _ => False | .qgate _ _ => False | .qmeas _ _ => False | .advice _ => False
    | _ => True

/-- no oracle query -/
def Machine.NoQuery (M : Machine) : Prop :=
  ∀ i ∈ M, match i with | .query _ _ _ => False | _ => True

/-- the environment of a run: the gate list the algorithm may apply, and the advice (a state on `adv`
qubits `0 … adv-1`) of which a fresh copy is delivered by `advice`. -/
structure Env where
  gates : List Gate
  adv : ℕ
  advState : QState

structure Config where
  pc : ℕ
  debt : ℕ
  regs : ℕ → List Bool
  nq : ℕ
  ψ : QState

noncomputable def Config.init (input : List Bool) : Config :=
  ⟨0, 0, fun r => if r = 0 then input else [], 0, Finsupp.single ∅ 1⟩

/-- numeral value of a stack (top = least significant bit) -/
def regVal (l : List Bool) : ℕ := ofBitsLE l

inductive Step
  | halt (out : Option (List Bool)) (ψ : QState)
  | next (c : Config) (usesCopy : Bool)
  | branch (c0 c1 : Config)
  | query (q : List Bool) (l : ℕ) (k : List Bool → Config)

open Function in
noncomputable def step (env : Env) (M : Machine) (c : Config) : Step :=
  if 0 < c.debt then .next { c with debt := c.debt - 1 } false else
  match M[c.pc]? with
  | none => .halt none c.ψ
  | some ins =>
    match ins with
    | .push r b => .next { c with pc := c.pc + 1, regs := update c.regs r (b :: c.regs r) } false
    | .pop r j0 j1 jE =>
      match c.regs r with
      | [] => .next { c with pc := jE } false
      | b :: t => .next { c with pc := if b then j1 else j0, regs := update c.regs r t } false
    | .jmp j => .next { c with pc := j } false
    | .coin r =>
      .branch
        { c with pc := c.pc + 1, regs := update c.regs r (false :: c.regs r),
                 ψ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • c.ψ }
        { c with pc := c.pc + 1, regs := update c.regs r (true :: c.regs r),
                 ψ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • c.ψ }
    | .halt => .halt (some (c.regs 1)) c.ψ
    | .query rq ra rl =>
      .query (c.regs rq) (c.regs rl).length
        (fun a => { c with pc := c.pc + 1,
                           regs := update (update (update c.regs rq []) rl []) ra a })
    | .qalloc r =>
      .next { c with pc := c.pc + 1, debt := (Nat.bits c.nq).length, regs := update c.regs r (Nat.bits c.nq),
                     nq := c.nq + 1 } false
    | .qgate gi rs =>
      match env.gates[gi]? with
      | none => .halt none c.ψ
      | some g =>
        if h : rs.length = g.k ∧ (∀ r ∈ rs, regVal (c.regs r) < c.nq) ∧
            Function.Injective (fun j : Fin g.k => regVal (c.regs (rs.getD j 0))) then
          .next { c with pc := c.pc + 1, debt := (rs.map fun r => (c.regs r).length).sum,
                         ψ := applyGate g.mat (fun j => regVal (c.regs (rs.getD j 0))) c.ψ } false
        else .halt none c.ψ
    | .qmeas rq ro =>
      if regVal (c.regs rq) < c.nq then
        .branch
          { c with pc := c.pc + 1, debt := (c.regs rq).length,
                   regs := update c.regs ro (false :: c.regs ro),
                   ψ := c.ψ.filter (fun S => decide (regVal (c.regs rq) ∈ S) = false) }
          { c with pc := c.pc + 1, debt := (c.regs rq).length,
                   regs := update c.regs ro (true :: c.regs ro),
                   ψ := c.ψ.filter (fun S => decide (regVal (c.regs rq) ∈ S) = true) }
      else .halt none c.ψ
    | .advice r =>
      .next { c with pc := c.pc + 1, debt := env.adv, regs := update c.regs r (Nat.bits c.nq),
                     nq := c.nq + env.adv,
                     ψ := c.ψ.sum fun S a => env.advState.sum fun T b =>
                       Finsupp.single (S ∪ T.image (· + c.nq)) (a * b) } true

/-- An oracle: stateless, randomized, time unrestricted: a distribution on answers for every instance
string; every query is answered by a fresh independent run. -/
abbrev Oracle := List Bool → PMF (List Bool)

/-- Probability weight of the runs that halt within `t` ticks with an output satisfying `E`.
An answer of the oracle is read only up to the bit length `l` given by the algorithm (`a.take l`). -/
noncomputable def prob (env : Env) (O : Oracle) (M : Machine) (E : Option (List Bool) → Prop) :
    ℕ → Config → ℝ≥0∞
  | 0, _ => 0
  | t + 1, c =>
    match step env M c with
    | .halt out ψ => if E out then ENNReal.ofReal ψ.normSq else 0
    | .next c' _ => prob env O M E t c'
    | .branch c0 c1 => prob env O M E t c0 + prob env O M E t c1
    | .query q l k => ∑' a, O q a * prob env O M E t (k (a.take l))

/-- Probability that the run on `input` halts (in any time) with an output satisfying `E`. -/
noncomputable def Pr (env : Env) (O : Oracle) (M : Machine) (input : List Bool)
    (E : Option (List Bool) → Prop) : ℝ≥0∞ :=
  ⨆ t, prob env O M E t (Config.init input)

/-- Worst-case bounds over ALL computation paths (every coin, every measurement outcome whether or not of
probability zero, every oracle answer): halts within `t` ticks, requests at most `kc` copies of the advice,
makes at most `qc` oracle queries, and every halting output satisfies `P`. -/
def Bounded (env : Env) (M : Machine) (P : Option (List Bool) → Prop) :
    ℕ → ℕ → ℕ → Config → Prop
  | 0, _, _, _ => False
  | t + 1, kc, qc, c =>
    match step env M c with
    | .halt out _ => P out
    | .next c' uc => (uc = true → 1 ≤ kc) ∧ Bounded env M P t (if uc then kc - 1 else kc) qc c'
    | .branch c0 c1 => Bounded env M P t kc qc c0 ∧ Bounded env M P t kc qc c1
    | .query _ l k => 1 ≤ qc ∧ ∀ a : List Bool, Bounded env M P t kc (qc - 1) (k (a.take l))

/-- the list of queries made along the path determined by the coin/measurement choices `coins` (consumed in
order at each branching) and the answer stream `ans` (the `i`-th query is answered by `ans i`), within `t` ticks -/
noncomputable def trace (env : Env) (M : Machine) :
    ℕ → Config → (ℕ → Bool) → (ℕ → List Bool) → List (List Bool)
  | 0, _, _, _ => []
  | t + 1, c, coins, ans =>
    match step env M c with
    | .halt _ _ => []
    | .next c' _ => trace env M t c' coins ans
    | .branch c0 c1 =>
      trace env M t (if coins 0 then c1 else c0) (fun i => coins (i + 1)) ans
    | .query q l k => q :: trace env M t (k ((ans 0).take l)) coins (fun i => ans (i + 1))

/-- the queries do not depend on the answers: for every coin stream the `i`-th query is the same string for any
two answer streams (when both runs make an `i`-th query). -/
def NonAdaptive (env : Env) (M : Machine) (input : List Bool) : Prop :=
  ∀ (t t' : ℕ) (coins : ℕ → Bool) (ans ans' : ℕ → List Bool) (i : ℕ) (q q' : List Bool),
    (trace env M t (Config.init input) coins ans)[i]? = some q →
    (trace env M t' (Config.init input) coins ans')[i]? = some q' → q = q'

/-- the probability event "the machine halts with output `some x` and `x` decodes (as a prefix) to `a : α`
with `P a`" -/
def OutGood {α : Type} [Codec α] (P : α → Prop) : Option (List Bool) → Prop :=
  fun o => ∃ x a r, o = some x ∧ (Codec.dec x : Option (α × List Bool)) = some (a, r) ∧ P a

/-- time bound for runs on `input`, no condition on outputs; copies and queries are unconstrained
(each costs at least one tick) -/
def TimeBounded (env : Env) (M : Machine) (input : List Bool) (T : ℕ) : Prop :=
  Bounded env M (fun _ => True) T T T (Config.init input)

/-! ## 4. Circuits (Section 19.1) -/

inductive CInstr
  | gate (i : ℕ) (pos : List ℕ)
  | meas (j : ℕ)

/-- A circuit: input register of capacity `cap` (qubits `0 … 2cap-1`: the first `cap` hold the input bits,
padded with `0`; the next `cap` mark which positions are real), then the `adv` advice qubits, then workspace;
`nq` qubits in all; a list of gates and single-qubit measurements; the output register `outs`. -/
structure Circuit where
  cap : ℕ
  adv : ℕ
  nq : ℕ
  instrs : List CInstr
  outs : List ℕ

/-- size = number of qubits, gates and measurements -/
def Circuit.size (c : Circuit) : ℕ := c.nq + c.instrs.length

def CInstr.toTriple : CInstr → Bool × ℕ × List ℕ
  | .gate i pos => (false, i, pos)
  | .meas j => (true, j, [])

def CInstr.ofTriple : Bool × ℕ × List ℕ → CInstr
  | (false, i, pos) => .gate i pos
  | (true, j, _) => .meas j

instance : Codec Circuit :=
  ⟨fun c => Codec.enc ((c.cap, c.adv, c.nq), (c.instrs.map CInstr.toTriple, c.outs)),
   fun l => match (Codec.dec l : Option (((ℕ × ℕ × ℕ) × (List (Bool × ℕ × List ℕ) × List ℕ)) × List Bool)) with
     | some (((a, b, c), (is, o)), r) => some (⟨a, b, c, is.map CInstr.ofTriple, o⟩, r)
     | none => none⟩

/-- Well-formed circuit over a gate list: gates exist, act on distinct qubits of the circuit; the input
register, and every qubit after it has been measured, is used only as a control; the output qubits exist. -/
def Circuit.WF (gates : List Gate) (c : Circuit) : Prop :=
  2 * c.cap + c.adv ≤ c.nq ∧ (∀ j ∈ c.outs, j < c.nq) ∧
  ∀ t (h : t < c.instrs.length),
    match c.instrs[t] with
    | .meas j => j < c.nq
    | .gate i pos =>
      ∃ g, gates[i]? = some g ∧ pos.length = g.k ∧ pos.Nodup ∧ (∀ j ∈ pos, j < c.nq) ∧
        ∀ p (hp : p < pos.length),
          (pos[p] < 2 * c.cap ∨ ∃ s < t, c.instrs[s]? = some (.meas pos[p])) → g.IsCtrl p

/-- qubits holding the input `x` (length at most `cap`) -/
def inputSet (cap : ℕ) (x : List Bool) : Finset ℕ :=
  (Finset.range cap).filter (fun i => x.getD i false = true) ∪
    ((Finset.range cap).filter (fun i => i < x.length)).image (· + cap)

/-- an advice state is a unit vector on the qubits `0 … adv-1` -/
def IsAdvice (adv : ℕ) (ψ : QState) : Prop :=
  (∀ T ∈ ψ.support, ∀ j ∈ T, j < adv) ∧ ψ.normSq = 1

noncomputable def Circuit.init (c : Circuit) (ψ : QState) (x : List Bool) : QState :=
  ψ.sum fun T b => Finsupp.single (inputSet c.cap x ∪ T.image (· + 2 * c.cap)) b

noncomputable def CInstr.apply (gates : List Gate) : CInstr → QState → QState
  | .gate i pos, ψ =>
    match gates[i]? with
    | some g => applyGate g.mat (fun j => pos.getD j 0) ψ
    | none => ψ
  | .meas _, ψ => ψ

/-- state at the end of `D°` (measurements removed): the outcomes of `D` have the distribution of the
measurement of `outs` in the computational basis at the end of `D°` (Section 19.1). -/
noncomputable def Circuit.final (gates : List Gate) (c : Circuit) (ψ : QState) (x : List Bool) : QState :=
  c.instrs.foldl (fun s ins => ins.apply gates s) (c.init ψ x)

/-- probability that the output register reads a string satisfying `P`, on input `x` with a fresh copy of advice `ψ` -/
noncomputable def Circuit.probWhere (gates : List Gate) (c : Circuit) (ψ : QState) (x : List Bool)
    (P : List Bool → Prop) : ℝ :=
  let f := c.final gates ψ x
  ∑ S ∈ f.support, if P (c.outs.map (fun j => decide (j ∈ S))) then ‖f S‖ ^ 2 else 0

/-! ## 5. Gate sets (Section 19.1) -/

/-- the pair of rationals within `2^{-j}` of the real and imaginary parts of `z` -/
def ApproxC (z : ℂ) (j : ℕ) : (ℚ × ℚ) → Prop :=
  fun p => |(p.1 : ℝ) - z.re| ≤ (2 : ℝ)⁻¹ ^ j ∧ |(p.2 : ℝ) - z.im| ≤ (2 : ℝ)⁻¹ ^ j

/-- A fixed finite universal gate set: contains Hadamard, NOT, CNOT, Toffoli and inverses of all its gates;
universal on `K ≥ 2` qubits up to a global phase; its matrix entries are computable to additive error `2^{-j}`
in time polynomial in `j` (by a classical machine, indexed by gate, row, column as bit masks, and `j`). -/
structure GateSet where
  gates : List Gate
  valid : ∀ g ∈ gates, g.IsValid
  has_h : hadamardGate ∈ gates
  has_not : notGate ∈ gates
  has_cnot : cnotGate ∈ gates
  has_toffoli : toffoliGate ∈ gates
  has_inv : ∀ g ∈ gates, g.inv ∈ gates
  universal : ∃ K : ℕ, 2 ≤ K ∧ ∀ U ∈ Matrix.unitaryGroup (Fin K → Bool) ℂ,
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ w : List (Σ i : Fin gates.length, {pos : Fin (gates.get i).k → Fin K // Function.Injective pos}),
        ∀ x y, ‖(w.map (fun p => Gate.embed K (gates.get p.1) p.2.1)).prod x y - z * U x y‖ < ε
  computable : ∃ (M : Machine) (c e : ℕ), M.IsClassical ∧ M.NoQuery ∧
    ∀ (gi : Fin gates.length) (xn yn j : ℕ),
      Bounded ⟨[], 0, 0⟩ M
        (OutGood (fun p : ℚ × ℚ =>
          ApproxC ((gates.get gi).mat (fun i => xn.testBit i) (fun i => yn.testBit i)) j p))
        (c * (j + 2) ^ e) 0 0
        (Config.init (Codec.enc (((gi : ℕ), xn), (yn, j))))

/-- environment of a run on a gate set with the advice `ψ` on `adv` qubits -/
def GateSet.env (G : GateSet) (adv : ℕ) (ψ : QState) : Env := ⟨G.gates, adv, ψ⟩

/-- environment of a classical run -/
def classicalEnv : Env := ⟨[], 0, 0⟩


/-! ## 6. Problems, instances, oracles -/

/-- Probability that the answer of the oracle on the instance string `inst` satisfies `good`
(over the oracle's own randomness; the whole answer is judged, not its truncation). -/
noncomputable def answerProb (O : Oracle) (inst : List Bool) (good : List Bool → Prop) : ℝ≥0∞ :=
  ∑' a, if good a then O inst a else 0

/-! ### SIS (Definition 1.1).  `Z_q` is `Fin q`; `β² = b2 ∈ ℕ` so that `‖z‖ ≤ β` is `Σ z_i² ≤ b2`. -/

def IsSISSol (m q b2 n : ℕ) (A : Fin n → Fin m → Fin q) (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ (∀ i, (q : ℤ) ∣ ∑ j, ((A i j).val : ℤ) * z j) ∧ ∑ j, z j ^ 2 ≤ (b2 : ℤ)

def encSISInst {n m q : ℕ} (A : Fin n → Fin m → Fin q) : List Bool :=
  Codec.enc (List.ofFn fun i => List.ofFn fun j => (A i j).val)

/-- success probability of an oracle on uniform random instances of `SIS_{n,m,q,β}` -/
noncomputable def sisSuccess (n m q b2 : ℕ) (O : Oracle) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) ^ (n * m))⁻¹ * ∑ A : Fin n → Fin m → Fin q,
    answerProb O (encSISInst A) fun a =>
      ∃ l r, (Codec.dec a : Option (List ℤ × List Bool)) = some (l, r) ∧ l.length = m ∧
        IsSISSol m q b2 n A (fun i => l.getD i 0)

/-! ### The distribution `W_n` (Definition 12.2) -/

abbrev FiniteIdx (n : ℕ) := {L : Submodule ℤ (Fin n → ℤ) // Finite ((Fin n → ℤ) ⧸ L)}

/-- `ω(τ) = max{0, 1 - |log τ|}` with `log = log₂` -/
noncomputable def omegaW (τ : ℝ) : ℝ := max 0 (1 - |Real.logb 2 τ|)

/-- weight of `L` in `W_n`: `m^{-n} ω(m / S^n)` with `S = 2^{14 n}` and `m` the index of `L` -/
noncomputable def wnWeight (n : ℕ) (L : FiniteIdx n) : ℝ≥0∞ :=
  ENNReal.ofReal (((Nat.card ((Fin n → ℤ) ⧸ L.1) : ℕ) : ℝ) ^ (-(n : ℤ)) *
    omegaW (((Nat.card ((Fin n → ℤ) ⧸ L.1) : ℕ) : ℝ) / ((2 : ℝ) ^ (14 * n)) ^ n))

/-- the Hermite normal form: columns form a basis, upper triangular, positive diagonal, entries right of the
diagonal in each row reduced modulo the diagonal entry -/
def IsHNF {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (L : Submodule ℤ (Fin n → ℤ)) : Prop :=
  (∀ i j, j < i → H i j = 0) ∧ (∀ i, 0 < H i i) ∧ (∀ i j, i < j → 0 ≤ H i j ∧ H i j < H i i) ∧
  L = Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j)

noncomputable def hnf {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Classical.epsilon fun H => IsHNF H L

def hnfQ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := H.map (Int.cast : ℤ → ℚ)

/-- success probability of an oracle on `W_n` (instance given by the HNF, as encoded string) -/
noncomputable def wnSuccess (n : ℕ) (O : Oracle) (good : Matrix (Fin n) (Fin n) ℤ → List Bool → Prop) :
    ℝ≥0∞ :=
  (∑' L : FiniteIdx n, wnWeight n L)⁻¹ *
    ∑' L : FiniteIdx n, wnWeight n L *
      answerProb O (Codec.enc (matListZ (hnf L.1))) (good (hnf L.1))

/-- HSVP_g: a nonzero vector of `Λ` of norm at most `g nd(Λ)` (answer: a rational vector) -/
def HSVPGood (n : ℕ) (g : ℝ) (H : Matrix (Fin n) (Fin n) ℤ) (a : List Bool) : Prop :=
  ∃ v r, (Codec.dec a : Option (List ℚ × List Bool)) = some (v, r) ∧ v.length = n ∧
    (ratVec v : Vec n) ∈ latt (hnfQ H) ∧ (ratVec v : Vec n) ≠ 0 ∧
    vnorm (ratVec v : Vec n) ≤ g * nd (hnfQ H)

/-- HSVP±_g: bit `false`: a nonzero vector of `Λ` of norm ≤ `g nd(Λ)`; bit `true`: a nonzero vector of `Λ*`
of norm ≤ `g / nd(Λ)` -/
def HSVPpmGood (n : ℕ) (g : ℝ) (H : Matrix (Fin n) (Fin n) ℤ) (a : List Bool) : Prop :=
  ∃ v b r, (Codec.dec a : Option ((List ℚ × Bool) × List Bool)) = some ((v, b), r) ∧ v.length = n ∧
    (ratVec v : Vec n) ≠ 0 ∧
    ((b = false ∧ (ratVec v : Vec n) ∈ latt (hnfQ H) ∧ vnorm (ratVec v : Vec n) ≤ g * nd (hnfQ H)) ∨
     (b = true ∧ (ratVec v : Vec n) ∈ dualIn (latt (hnfQ H)) ∧
        vnorm (ratVec v : Vec n) ≤ g / nd (hnfQ H)))

/-- a solver for `SIVP_γ` in rank `n`: on EVERY instance (nonsingular rational `n × n` basis) its answer is a
solution with probability at least `2/3` -/
def IsSIVPSolver (n : ℕ) (γ : ℝ) (O : Oracle) : Prop :=
  ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
    (2 / 3 : ℝ≥0∞) ≤ answerProb O (Codec.enc (matList B)) fun a =>
      ∃ vs r, (Codec.dec a : Option (List (List ℚ) × List Bool)) = some (vs, r) ∧ vecsValid n vs ∧
        SolvesSIVP (latt B) (vecsOf n vs) γ

/-! ### LWE (Definition 20.1) -/

/-- bit width of an element of `Z_q` -/
def lweW (q : ℕ) : ℕ := Nat.size (q - 1)

def bitsFixed (w v : ℕ) : List Bool := List.ofFn fun i : Fin w => v.testBit i

/-- the string given to the circuit: for each sample, `a_i` (`k` numbers of `lweW q` bits) then the first `d`
binary digits of `b_i` -/
def lweInput (k m q d : ℕ) (A : Fin m → Fin k → Fin q) (dig : Fin m → ℕ) : List Bool :=
  (List.finRange m).flatMap fun i =>
    (List.finRange k).flatMap (fun j => bitsFixed (lweW q) (A i j).val) ++ bitsFixed d (dig i)

/-- the first `d` binary digits of the fractional part, as a number below `2^d` -/
noncomputable def lweDigit (d : ℕ) (x : ℝ) : ℕ := ⌊Int.fract x * 2 ^ d⌋₊

/-- `m` independent errors of standard deviation `α/√(2π)` (variance `α²/(2π)`) -/
noncomputable def noiseMeasure (α : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (α ^ 2 / (2 * π)))

/-- expectation of `f s x` over an instance `x` of LWE with uniform secret `s` and uniform `a_i` -/
noncomputable def lweLaw (k m q d : ℕ) (α : ℝ) (f : (Fin k → Fin q) → List Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) ^ k)⁻¹ * ∑ s : Fin k → Fin q,
    ((q : ℝ≥0∞) ^ (k * m))⁻¹ * ∑ A : Fin m → Fin k → Fin q,
      ∫⁻ e, f s (lweInput k m q d A fun i =>
        lweDigit d ((((∑ j, (A i j).val * (s j).val) % q : ℕ) : ℝ) / q + e i)) ∂(noiseMeasure α m)

/-- expectation of `f x` over `m` uniform samples -/
noncomputable def uniLaw (k m q d : ℕ) (f : List Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) ^ (k * m))⁻¹ * ∑ A : Fin m → Fin k → Fin q,
    ((2 : ℝ≥0∞) ^ (d * m))⁻¹ * ∑ dig : Fin m → Fin (2 ^ d),
      f (lweInput k m q d A fun i => (dig i).val)

/-- the output register starts with the secret, `lweW q` bits per coordinate -/
def SecretIs (k q : ℕ) (s : Fin k → Fin q) (o : List Bool) : Prop :=
  ∀ j : Fin k, (j.val + 1) * lweW q ≤ o.length ∧
    ofBitsLE ((o.drop (j.val * lweW q)).take (lweW q)) = (s j).val

/-- `δ`-solver: well-formed circuit with advice `ψ`, input register large enough, finds the secret with
probability at least `δ` over secret, samples, errors and the circuit's measurements -/
def IsDeltaSolver (G : GateSet) (k m q : ℕ) (α δ : ℝ) (d : ℕ) (D : Circuit) (ψ : QState) : Prop :=
  D.WF G.gates ∧ IsAdvice D.adv ψ ∧ m * (k * lweW q + d) ≤ D.cap ∧
  ENNReal.ofReal δ ≤ lweLaw k m q d α fun s x =>
    ENNReal.ofReal (D.probWhere G.gates ψ x (SecretIs k q s))

/-- `δ`-distinguisher: one output bit, advantage (difference of acceptance probabilities on LWE instances with
uniform secret and on `m` uniform samples) at least `δ` in absolute value -/
def IsDeltaDistinguisher (G : GateSet) (k m q : ℕ) (α δ : ℝ) (d : ℕ) (D : Circuit) (ψ : QState) : Prop :=
  D.WF G.gates ∧ IsAdvice D.adv ψ ∧ m * (k * lweW q + d) ≤ D.cap ∧ D.outs.length = 1 ∧
  δ ≤ |(lweLaw k m q d α fun _ x =>
          ENNReal.ofReal (D.probWhere G.gates ψ x fun o => o.head? = some true)).toReal -
       (uniLaw k m q d fun x =>
          ENNReal.ofReal (D.probWhere G.gates ψ x fun o => o.head? = some true)).toReal|

/-- a circuit (no advice) solving `GapSVP_γ'` in rank `m+1` on every instance `(B, d)` whose encoding has bit
length at most `b`, correct with probability at least `2/3`; the answer is the first output bit
(`true` = YES: correct if `λ₁ ≤ d`; `false` = NO: correct if `λ₁ > γ' d`) -/
def IsGapSVPCircuit (G : GateSet) (m : ℕ) (γ' : ℚ) (b : ℕ) (D : Circuit) : Prop :=
  D.WF G.gates ∧ D.adv = 0 ∧ b ≤ D.cap ∧ 1 ≤ D.outs.length ∧
  ∀ (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (d : ℚ), B.det ≠ 0 → 0 < d →
    bitLen (matList B, d) ≤ b →
    (2 / 3 : ℝ) ≤ D.probWhere G.gates (Finsupp.single ∅ 1) (Codec.enc (matList B, d)) fun o =>
      ∃ y, o.head? = some y ∧
        ((y = true → succMin (latt B) 1 ≤ d) ∧ (y = false → (γ' : ℝ) * d < succMin (latt B) 1))

/-- hypotheses of Corollary 18.2 on `n, m, γ'` -/
def Cor182Hyp (n m : ℕ) (γ' : ℚ) : Prop :=
  2 ≤ n ∧ max n 50 ≤ m ∧ 1 ≤ γ' ∧ (γ' : ℝ) ≤ (1.1 : ℝ) ^ m ∧
  (7 * (γ' : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)) ^ ((n : ℝ) / m) ≤ 0.2 * Real.sqrt m

/-! ## 7. The claims -/

/-- Theorem A, first algorithm. -/
theorem reading_thm_A_a :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ), M.IsClassical ∧
    ∀ (n m q b2 : ℕ) (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ b2 → 0 < δ → δ ≤ 1 →
      C * Real.sqrt b2 * Real.sqrt (n * Real.logb 2 n) ≤ q →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
        let input := Codec.enc (((n, m, q), (b2, δ)), matList B)
        let ε : ℝ := ((δ : ℝ) / (n * m)) ^ C
        TimeBounded classicalEnv M input (c * (input.length + m + ⌈(1 / δ : ℚ)⌉₊ + 2) ^ e) ∧
        ∀ O : Oracle, ENNReal.ofReal δ ≤ sisSuccess n m q b2 O →
          ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
            Pr classicalEnv O M input (OutGood fun vs : List (List ℚ) =>
              vecsValid n vs ∧
              SmoothCover (latt B) (vecsOf n vs) (fun L' => C * Real.sqrt b2 * Real.sqrt n * eta ε L') ∧
              ApproxFilt (latt B) (vecsOf n vs)
                (C * Real.sqrt b2 * Real.sqrt (n * Real.logb 2 (n * m / δ)))) := sorry

/-- Theorem A, second algorithm (CVP in rank `n - 1`). -/
theorem reading_thm_A_b :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ), M.IsClassical ∧
    ∀ (n m q b2 : ℕ) (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ b2 → 0 < δ → δ ≤ 1 →
      C * Real.sqrt b2 * Real.sqrt (n * Real.logb 2 n) ≤ q →
      ∀ (B₀ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ) (t : Fin (n - 1) → ℚ), B₀.det ≠ 0 →
        let input := Codec.enc (((n, m, q), (b2, δ)), (matList B₀, List.ofFn t))
        TimeBounded classicalEnv M input
          (c * (input.length + m + ⌈(1 / δ : ℚ)⌉₊ + ⌈Real.sqrt b2⌉₊ + 2) ^ e) ∧
        ∀ O : Oracle, ENNReal.ofReal δ ≤ sisSuccess n m q b2 O →
          ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
            Pr classicalEnv O M input (OutGood fun v : List ℚ =>
              v.length = n - 1 ∧ (ratVec v : Vec (n - 1)) ∈ latt B₀ ∧
              vnorm ((ratVec v : Vec (n - 1)) - fun i => (t i : ℝ)) ≤
                C * Real.sqrt b2 * Real.sqrt (n * Real.logb 2 (n * m * Real.sqrt b2 / δ)) *
                  ⨅ x : latt B₀, vnorm (x.1 - fun i => (t i : ℝ))) := sorry

/-- Theorem B(a), with the statement on non-adaptive queries. -/
theorem reading_thm_B_a :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ) (K : ℝ), 0 < K ∧ M.IsClassical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ (2 - (n : ℤ)) ≤ δ → δ ≤ 1 →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
        let input := Codec.enc (((n, g), (γ, δ)), matList B)
        let T := c * (input.length + ⌈(1 / δ : ℚ)⌉₊ + 2) ^ e
        Bounded classicalEnv M (fun _ => True) T T ⌈K * n ^ 2 / δ⌉₊ (Config.init input) ∧
        NonAdaptive classicalEnv M input ∧
        ∀ O : Oracle, ENNReal.ofReal δ ≤ wnSuccess n O (HSVPpmGood n g) →
          ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
            Pr classicalEnv O M input (OutGood fun vs : List (List ℚ) =>
              vecsValid n vs ∧ SolvesSIVP (latt B) (vecsOf n vs) (C * Real.sqrt n * g)) := sorry

/-- Theorem B(b). -/
theorem reading_thm_B_b :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ), M.IsClassical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ (2 - (n : ℤ)) ≤ δ → δ ≤ 1 →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
        let input := Codec.enc (((n, g), (γ, δ)), matList B)
        TimeBounded classicalEnv M input (c * (input.length + ⌈(1 / δ : ℚ)⌉₊ + 2) ^ e) ∧
        ∀ O : Oracle, IsSIVPSolver n γ O →
          ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
            Pr classicalEnv O M input (OutGood fun vs : List (List ℚ) =>
              vecsValid n vs ∧
              ApproxFilt (latt B) (vecsOf n vs)
                (C * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 n) * (γ : ℝ) ^ 2)) := sorry

/-- Theorem B(c). -/
theorem reading_thm_B_c :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ), M.IsClassical ∧
    ∀ (n : ℕ) (g γ δ : ℚ), C ≤ n → 0 < g → 1 ≤ γ → (2 : ℝ) ^ (2 - (n : ℤ)) ≤ δ → δ ≤ 1 →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
        let input := Codec.enc (((n, g), (γ, δ)), matList B)
        TimeBounded classicalEnv M input (c * (input.length + ⌈(1 / δ : ℚ)⌉₊ + 2) ^ e) ∧
        ∀ O : Oracle, ENNReal.ofReal δ ≤ wnSuccess n O (HSVPGood n g) →
          ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
            Pr classicalEnv O M input (OutGood fun vs : List (List ℚ) =>
              vecsValid n vs ∧
              ApproxFilt (latt B) (vecsOf n vs)
                (C * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 (n / δ)) * (g : ℝ) ^ 2)) := sorry

/-- Theorem C. -/
theorem reading_thm_C : ∀ G : GateSet,
    ∃ C : ℝ, 0 < C ∧ ∃ (M : Machine) (c e : ℕ), M.NoQuery ∧
    ∀ (n k m q : ℕ) (α δ : ℚ), 2 ≤ n → 2 ≤ k → 1 ≤ m → 2 ≤ q → n ≤ k → 0 < α → α < 1 →
      0 < δ → δ ≤ 1 → 2 * Real.sqrt n ≤ α * q →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
      ∀ (D : Circuit) (ψ : QState) (d : ℕ) (isSolver : Bool),
        (isSolver = true → IsDeltaSolver G k m q α δ d D ψ) →
        (isSolver = false → IsDeltaDistinguisher G k m q α δ d D ψ) →
        let input := Codec.enc (((k, m, q), (α, δ)), ((d, isSolver), (matList B, D)))
        let ε : ℝ := ((δ : ℝ) / (n * m * Real.log (2 / α))) ^ C
        let T := c * (⌈(m : ℚ) / δ⌉₊ + bitLen q + D.size + bitLen (matList B) + bitLen α +
                      bitLen δ + 2) ^ e
        Bounded (G.env D.adv ψ) M (fun _ => True) T T T (Config.init input) ∧
        ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
          Pr (G.env D.adv ψ) (fun _ => PMF.pure []) M input (OutGood fun vs : List (List ℚ) =>
            vecsValid n vs ∧
            SmoothCover (latt B) (vecsOf n vs) (fun L' => C * n / α * eta ε L')) := sorry

/-- Corollary 18.2, with the sentence "in particular" as a second conjunct. -/
theorem reading_cor_18_2 : ∀ G : GateSet,
    ∃ (φ : Polynomial ℕ) (M : Machine) (c e : ℕ) (K : ℝ), 0 < K ∧ M.NoQuery ∧
    (∀ (n m : ℕ) (γ' : ℚ), Cor182Hyp n m γ' →
      ∀ B : Matrix (Fin n) (Fin n) ℚ, B.det ≠ 0 →
      ∀ D : Circuit, IsGapSVPCircuit G m γ' (φ.eval (m + bitLen γ')) D →
        let input := Codec.enc ((m, γ'), (matList B, D))
        let T := c * (m + D.size + bitLen γ' + bitLen (matList B) + 2) ^ e
        Bounded (G.env 0 (Finsupp.single ∅ 1)) M (fun _ => True) T T T (Config.init input) ∧
        ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ n) ≤
          Pr (G.env 0 (Finsupp.single ∅ 1)) (fun _ => PMF.pure []) M input
            (OutGood fun vs : List (List ℚ) =>
              vecsValid n vs ∧
              ApproxFilt (latt B) (vecsOf n vs) (K * n * Real.sqrt (m * Real.logb 2 m) * γ'))) ∧
    (∀ c₀ : ℕ, ∃ K₁ K₂ : ℝ, ∀ (n : ℕ) (γ' : ℚ), 2 ≤ n → 1 ≤ γ' → (γ' : ℝ) ≤ (n : ℝ) ^ c₀ →
      ∃ m : ℕ, (m : ℝ) ≤ K₁ * n ∧ Cor182Hyp n m γ' ∧
        K * n * Real.sqrt (m * Real.logb 2 m) * γ' ≤
          K₂ * (n : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.logb 2 n) * γ') := sorry

end ReaderLat2B

/-!
# Ambiguities and choices (reader B)

## Algorithm model
* One machine type for classical and quantum algorithms: a finite `List Instr` fixed before the input (the
  statements put `∃ M` before every `∀` over the parameters, the instance and the oracle). Registers are stacks of
  bits (unbounded count, finitely many used). Input = stack 0, output = stack 1 at `halt`. Stronger than a
  finite program (arbitrary function of the input) is excluded; weaker than a RAM only up to polynomial overhead.
* Time = ticks. Plain instructions cost 1; `qalloc`, `qgate`, `qmeas` cost 1 plus the bit lengths of the
  qubit addresses they read/write; `advice` costs 1 plus the number of qubits prepared (preparing a qubit = one
  step, Section 19.1); a query costs 1 (Section 1.1), although the query string may be long. No step does
  arithmetic on unbounded numbers: all numerals are bit stacks handled bit by bit.
* "Runs in time polynomial in …": `Bounded` quantifies over ALL computation paths (all coins, all measurement
  outcomes including probability-zero ones, all oracle answers) and demands halting within `T = c·(…)^e`; `c, e`
  are chosen after `C` and the machine but before the inputs. This is a worst-case reading, stronger than
  "expected" or "with high probability". Polynomials in several variables are replaced by `c·(sum + 2)^e`
  (equivalent). `1/δ` is `⌈1/δ⌉₊`; "polynomial in m/δ" is `⌈m/δ⌉₊`; polynomial in `β` uses `⌈√b2⌉₊`.
* Input encoding: `Codec` (self-delimiting binary: ℕ by unary length + numeral, ℤ by sign, ℚ by numerator and
  denominator, lists with length prefix, pairs by concatenation, circuits by `cap, adv, nq`, instruction triples,
  output list). Bit length = length of that string. Matrices are encoded row by row (`matList`); `n` (and `m, q,
  β², δ, g, γ`) are part of the input, as the theorems say "given these numbers". The decoder is a prefix decoder:
  trailing bits are ignored (needed because a circuit's output register has fixed length).
* Success "with probability at least 1 − 2^{-n}" = `Pr` (the total weight, over the algorithm's own coins and the
  oracle's fresh randomness, of paths that halt with an output having the property) is at least `1 − 2^{-n}`.
  The oracle is quantified AFTER the algorithm and the input; the probability is over everything random in the
  run (the oracle's success hypothesis is a statement about the oracle alone). For quantum runs, measurement
  branches carry unnormalized states; the weight of a halting path is the squared norm. `Pr` is a `⨆` over
  fuel of monotone partial sums; weights are `ℝ≥0∞`, so no junk from non-summable `tsum`.
* In (a) of Theorem A the two conclusions ("finds … such that … ; moreover approximate …") are required to hold
  jointly in the same event of probability ≥ 1 − 2^{-n} (the stronger reading).
* Theorem A is split in two statements as the brief asks, so `C` is existentially quantified in each (the paper
  shares one `C`; taking the larger of two valid constants should not matter but I did not prove monotonicity).
  Likewise B(a), B(b), B(c) each have their own `C`, and their own machine.
* The hypothesis `β ≥ 1, β² ∈ ℤ` is `b2 ≥ 1` with `β = √b2` (real). `‖z‖ ≤ β` is `Σ z_i² ≤ b2` exactly.
  `δ, g, γ, α` are rational (`ℚ`) as stated; `C` is a positive real; `ε = (δ/(nm))^C` is a real power.
  `log = logb 2` (Section 2.1) and `ln = Real.log`. Junk: `logb 2 n` with `n ≥ 2`, `logb 2 (nm/δ) ≥ 1`;
  `log(n/δ)` in B(c) is `≥ log n > 0` for `n ≥ C` large; B(b)/(c) with `C < 2` could make `n = 1` allowed and the
  factor 0 — then the claim is false for that `C`, which only forces `C` larger (never easier). `Real.sqrt` is only
  applied to nonnegative arguments (sums of squares, `n log n`, `n · log(..)` with log > 0). `n - 1` in A(b) has
  `n ≥ 2`. Division by 0: `δ > 0`, `α > 0`, `n m ln(2/α) > 0` since `α < 1`. ℕ subtraction appears only in
  `kc - 1`, `qc - 1`, `t - ...` guarded by the preceding hypotheses in `Bounded`, in `q - 1` (`q ≥ 2`), and `n - 1`.
* The quantum path of Theorem A and B never uses the quantum instructions: `M.IsClassical`. In C and Cor 18.2:
  `M.NoQuery` (the solver is the circuit, not an oracle).

## Oracles and solvers (Section 1.1)
* An oracle is `List Bool → PMF (List Bool)`: for each instance string a distribution on answers; each query is a
  fresh independent draw (stateless, randomized, time unrestricted since only the distribution matters, one tick
  per query). The answer is read only up to the bit length `l` that the algorithm fixes (`query rq ra rl`: `l` is the
  length of stack `rl`): the machine sees `a.take l`. Oracle success is judged on the whole answer decoded as a
  prefix, so an answer longer than `l` that is a solution is read truncated; the algorithm must set `l` ≥ the maximal
  bit length of a solution (polynomially bounded) — an upper bound replaces it, as the paper says.
* Success probability of an oracle on a distribution = average over instances of the probability of a correct
  answer: SIS uniform on `Z_q^{n×m}` (`Z_q = Fin q`); `W_n` as in Definition 12.2.
* A "solver" (B(b), Cor. 18.2): correct with probability ≥ 2/3 on EVERY instance (rank `n` nonsingular rational
  bases). In B(b) the solver is for SIVP_γ with `γ` given to the algorithm.
* Non-adaptivity (B(a)): for every coin stream, the `i`-th query string is the same for every two answer
  streams. Stronger than needed (also forces control flow to be answer-independent); the number of queries is at
  most `⌈K n²/δ⌉` on every path (`K` an absolute constant, the O(·)).

## Lattices
* `Vec n = Fin n → ℝ`, hand-made inner product/norm (no `WithLp`). `latt B = span_ℤ(columns of B)`. Sublattices =
  `ℤ`-submodules `L' ≤ L`. Successive minima `succMin` via `sInf` (nonempty for `i ≤ rank`; used only for
  `i ∈ {1, n}` of full-rank lattices; for the empty case `sInf = 0` would make a claim harder, not easier).
* `eta ε L'`: `sInf` of `{s > 0 : Σ_{w ∈ L'*∖0} exp(−π s² ‖w‖²) ≤ ε}` in `ℝ≥0∞` (no junk `tsum`); `ρ_{1/s}(w) =
  exp(−π ‖w‖²/(1/s)²)`; dual taken inside the real span of `L'`.
* Definition 1.2 `ApproxFilt`, and `SmoothCover` for "L' ⊆ span{v_i : ‖v_i‖ ≤ f(L')} for every sublattice L' ≠ {0}" (the
  `v_i ∈ L` independent are part of the conclusion). `nd B = |det B|^{1/n}` (Definition 12.1); in HSVP±, `Λ*`
  is `dualIn Λ`, bit `false` = primal, `true` = dual (convention not fixed in the excerpt).
* Outputs are lists of rational vectors (`List (List ℚ)` of length `n` of lists of length `n`; CVP: `List ℚ`).
  The paper's "vectors in `ℚ^n`" is rational; real outputs are not allowed.
* CVP in A(b): `min` is `⨅ x : latt B₀` (attained; nonempty bounded below).
* `W_n`: sublattices of finite index of `ℤ^n` (subtype with `Finite` quotient), weight `m^{-n} ω(m/S^n)` with
  `ω(τ) = max(0, 1 − |log₂ τ|)`, `S = 2^{14n}`; normalizing constant `(∑' weights)⁻¹` in `ℝ≥0∞` (finite and positive
  in truth; if it were `0` or `∞` the success probability would be junk — it is not). Instance given by the HNF
  (Section 13.2 is not in the excerpt: I fix upper triangular, positive diagonal, entries right of the diagonal in a
  row reduced modulo the diagonal entry; `hnf` is chosen by `Classical.epsilon`, which is the unique such matrix).

## Quantum model
* Circuits: record `Circuit` with input register of `2·cap` qubits (input bits padded with 0, then a mask of the true
  length so that inputs of any length ≤ cap are distinguishable), `adv` advice qubits, workspace, an instruction list of
  gates (on distinct qubits) and single-qubit measurements, an output list. `size = nq + #instructions`. Semantics
  follow the paper's own remark: the output distribution equals measuring `outs` in the computational basis at the
  end of `D°` (measurements removed); `WF` imposes that the input register and measured qubits are afterwards
  only controls (a position that the gate matrix leaves unchanged).
* Gate set `GateSet`: finite list of gates, unitary matrices, contains H, NOT, CNOT, Toffoli and inverses of all its
  gates, universal up to global phase on some `K ≥ 2` qubits (entrywise limits of products of embedded gates),
  entries computable to `2^{-j}` in time poly in `j` by a classical machine of this same model. The paper fixes
  this gate set once; the claims quantify `∀ G` before `∃ C` and the algorithm (the algorithm may depend on `G`).
* Advice: `Env.advState` on `adv` qubits (a unit vector on those qubits); the instruction `advice` places a fresh
  copy on `adv` new qubits (tensor product, so independent copies) and costs `adv` ticks. The number of executions
  is bounded along every path by the third `Bounded` argument (copies ≤ `T`, same polynomial as the time).
  The algorithm obtains the circuit as a classical description (`Codec Circuit`) in its input and applies its gates
  and their inverses itself (a gate set closed under inverses), so "given as a circuit" and coherent calls are
  expressible; no "call" primitive that bypasses cost.
* Quantum algorithm = same machine: coins branch with amplitude `1/√2`, `qalloc` allocates a fresh `|0⟩` qubit,
  measurement branches (Born rule). No post-selection: the success probability is a total weight, not conditioned.
  Qubit indices are bit-numerals read from stacks (cost counts their length). A malformed gate application
  (non-injective positions, unknown qubit) halts with no output, which counts as failure.
* LWE (Definition 20.1): `LWE_{k,m,q,α}` with `ς = α`; samples `(a_i, b_i)`, `b_i = (⟨a_i,s⟩ mod q)/q + e_i mod 1`,
  `e_i` Gaussian of standard deviation `α/√(2π)` (`gaussianReal 0 (α²/(2π))`), truncated to `d` binary digits
  (`lweDigit`); `d` (and the solver/distinguisher bit) are given to the algorithm with the circuit (they appear in the
  input); the circuit's input has exactly `m (k·lweW q + d)` real bits. The solver's output must begin with the
  secret (`lweW q` bits per coordinate). δ-solver: probability ≥ δ (secret uniform, over everything); δ-distinguisher:
  one output bit, `|acc(LWE) − acc(uniform)| ≥ δ`; both taken with the quantum advice `ψ`. `lintegral` is the
  lower integral of a measurable function (no junk); `ENNReal.toReal` for the distinguisher has values ≤ 1.
* Theorem C: the time/copies polynomial is `c·(⌈m/δ⌉ + bitLen q + size D + bitLen basis + bitLen α + bitLen δ + 2)^e`;
  `k` and `d` are not in the list but are bounded by `size D` (the input register has `m(k·w + d)` qubits).
  The conclusion holds for the same vectors for all sublattices, jointly with independence, in one event.
* Corollary 18.2: `φ` a `Polynomial ℕ`, `b₀ = bitLen γ'` (encoding length of the rational), the circuit has no advice
  and works on all `GapSVP_γ'` instances `(B, d)` of encoding length ≤ `φ(m+b₀)`, answer = first output bit (`true` =
  YES). Hypotheses `n ≥ 2, m ≥ max(n,50), γ' ≥ 1, γ' ≤ 1.1^m, (7γ'm^{3/2})^{n/m} ≤ 0.2√m`. The factor "O(n√(m log m) γ')"
  is `K·n·√(m log₂ m)·γ'` with an absolute `K` chosen with `φ`; the sentence "in particular" (γ' ≤ n^c ⇒ m = O_c(n) and
  factor O_c(n^{3/2}√log n γ')) is the last conjunct: constants depend on `c`.
* Not modelled: the Siegel/LLL running-time facts, Fact 19.2 (a lemma, not a claim).
-/
