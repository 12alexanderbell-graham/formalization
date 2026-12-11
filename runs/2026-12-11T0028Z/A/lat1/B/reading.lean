import Mathlib

open scoped ENNReal
open Classical

namespace ReaderLat1B

/-! # Part 1 of "Galactic quasi-polynomial quantum algorithms ..." : blind reading B

Sections: 1. encodings and parsers; 2. the machine model (Definition A.8); 3. semantics
(probabilities, expectation, steps, qubits); 4. lattice notions; 5. T(m, β); 6. claims.
See the comment block at the end for every choice. -/

/-! ## 1. Input / output encoding -/

/-- An integer is two registers: a sign (0 or 1) and a magnitude. -/
def encInt (z : ℤ) : List ℕ := [if z < 0 then 1 else 0, z.natAbs]

/-- A rational is an integer (two registers) and a denominator (one register). -/
def encRat (q : ℚ) : List ℕ := encInt q.num ++ [q.den]

def encIntMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : List ℕ :=
  (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j => encInt (M i j)

def encRatMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) : List ℕ :=
  (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j => encRat (M i j)

def encRatVec {m : ℕ} (v : Fin m → ℚ) : List ℕ :=
  (List.finRange m).flatMap fun i => encRat (v i)

def encRatVecs {m : ℕ} (χ : Fin m → Fin m → ℚ) : List ℕ :=
  (List.finRange m).flatMap fun i => encRatVec (χ i)

/-- Bit length of a list of registers: each register counts `max 1 (bit length)`.
Signs count one bit each. -/
def bitLen (l : List ℕ) : ℕ := (l.map fun x => max 1 (Nat.size x)).sum

/-- Input: the Gram matrix `G` on the given basis, preceded by the rank. -/
def inpGram (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) : List ℕ := m :: encIntMat G

/-! ### Parsers (decoders of outputs). Unreduced fractions are accepted; denominator 0 is not. -/

abbrev Parser := StateT (List ℕ) Option

def pNat : Parser ℕ := fun l => match l with
  | [] => none
  | a :: r => some (a, r)

def pInt : Parser ℤ := do
  let s ← pNat
  let a ← pNat
  if s = 0 then pure (a : ℤ) else if s = 1 then pure (-(a : ℤ)) else failure

def pRat : Parser ℚ := do
  let n ← pInt
  let d ← pNat
  if d = 0 then failure else pure ((n : ℚ) / d)

def pListOf {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0 => pure []
  | k + 1 => do
    let a ← p
    let r ← pListOf p k
    pure (a :: r)

def pFn {α : Type} [Inhabited α] (m : ℕ) (p : Parser α) : Parser (Fin m → α) := do
  let l ← pListOf p m
  pure fun i => l.getD i default

/-- Run a parser and demand that the whole list is consumed. -/
def runAll {α : Type} (p : Parser α) (l : List ℕ) : Option α :=
  match p l with
  | some (a, []) => some a
  | _ => none

def decIntMat (m : ℕ) : List ℕ → Option (Matrix (Fin m) (Fin m) ℤ) :=
  runAll (do
    let l ← pListOf pInt (m * m)
    pure fun i j => l.getD (i.val * m + j.val) 0)

def decIntVec (m : ℕ) : List ℕ → Option (Fin m → ℤ) := runAll (pFn m pInt)

def decRatVec (m : ℕ) : List ℕ → Option (Fin m → ℚ) := runAll (pFn m pRat)

def decRatVecs (m : ℕ) : List ℕ → Option (Fin m → Fin m → ℚ) := runAll (pFn m (pFn m pRat))

/-- Theorem 1.4(b) output: `[0]` is 'none'; `1 :: v` is the lattice point with integer coordinates `v`. -/
def decPointOrNone (m : ℕ) (l : List ℕ) : Option (Option (Fin m → ℤ)) :=
  match l with
  | [0] => some none
  | 1 :: r => (decIntVec m r).map some
  | _ => none

/-- Theorem 1.4(d) output: number of summands, then for each summand its rank and
the integer coordinate vectors of a ℤ-basis of it. -/
def decSummands (m : ℕ) : List ℕ → Option (List (List (Fin m → ℤ))) :=
  runAll (do
    let r ← pNat
    pListOf (do
      let k ← pNat
      pListOf (pFn m pInt) k) r)

/-! ## 2. The algorithm model (Definition A.8) -/

/-- The fixed finite gate set: NOT, Hadamard, controlled Hadamard, CNOT, Toffoli,
diag(1,1,1,e^{2πi/16}) and its inverse; every gate is `nc` controls and one target. -/
inductive GateName
  | X | H | CH | CX | CCX | CP | CPinv

def GateName.nc : GateName → ℕ
  | .X => 0 | .H => 0 | .CH => 1 | .CX => 1 | .CCX => 2 | .CP => 1 | .CPinv => 1

/-- 2×2 matrix, row = output basis state, column = input basis state. -/
def mk2 (a b c d : ℂ) : Matrix Bool Bool ℂ := fun x y =>
  match x, y with
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

noncomputable def omega16 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 16)

noncomputable def invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- The matrix applied to the target when all controls are 1. -/
noncomputable def GateName.mat : GateName → Matrix Bool Bool ℂ
  | .X => mk2 0 1 1 0
  | .H => mk2 invSqrt2 invSqrt2 invSqrt2 (-invSqrt2)
  | .CH => mk2 invSqrt2 invSqrt2 invSqrt2 (-invSqrt2)
  | .CX => mk2 0 1 1 0
  | .CCX => mk2 0 1 1 0
  | .CP => mk2 1 0 0 omega16
  | .CPinv => mk2 1 0 0 omega16⁻¹

/-- Quantum memory: finitely supported vector over computational basis states of all
(naturally indexed) qubits; a basis state is the finite set of qubits that are 1.
Not normalized: the squared norm is the probability weight of the branch. -/
abbrev QState := Finset ℕ →₀ ℂ

noncomputable def wt (ψ : QState) : ℝ := ψ.sum fun _ a => Complex.normSq a

/-- Apply a controlled one-qubit gate to qubits (`cs` controls, `t` target; distinct). -/
noncomputable def applyGate (U : Matrix Bool Bool ℂ) (cs : List ℕ) (t : ℕ) (ψ : QState) : QState :=
  ψ.sum fun s a =>
    if ∀ q ∈ cs, q ∈ s then
      ∑ y : Bool, Finsupp.single (if y then insert t s else s.erase t)
        (a * U y (decide (t ∈ s)))
    else Finsupp.single s a

/-- Classical instructions (registers `R i : ℕ`) and quantum instructions. -/
inductive Instr
  | const (d v : ℕ)
  | move (d s : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)      -- truncated
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | mod (d a b : ℕ)
  | load (d a : ℕ)       -- R d := R (R a)
  | store (a s : ℕ)      -- R (R a) := R s
  | jmp (tgt : ℕ)
  | jlt (a b tgt : ℕ)
  | jeq (a b tgt : ℕ)
  | coin (d : ℕ)         -- fair random bit
  | gate (g : GateName) (ctrl : List ℕ) (t : ℕ)   -- registers holding qubit numbers
  | measure (q d : ℕ)
  | newCircuit
  | halt

inductive Status
  | running
  | crashed
  | halted (out : List ℕ)

structure Conf where
  pc : ℕ
  regs : ℕ → ℕ
  qmem : QState
  measured : Finset ℕ
  touched : Finset ℕ
  qubits : ℕ
  cost : ℕ
  status : Status

/-- `none`: still running; `some none`: crashed; `some (some l)`: halted with output `l`. -/
def Conf.result (c : Conf) : Option (Option (List ℕ)) :=
  match c.status with
  | .running => none
  | .crashed => some none
  | .halted l => some (some l)

def sz (n : ℕ) : ℕ := Nat.size n

def Conf.setReg (c : Conf) (d v k : ℕ) : Conf :=
  { c with pc := c.pc + 1, regs := Function.update c.regs d v, cost := c.cost + k }

def Conf.crash (c : Conf) : Conf := { c with status := .crashed }

/-- One instruction; returns the list of branches. -/
noncomputable def stepInstr (ins : Instr) (c : Conf) : List Conf :=
  let R := c.regs
  match ins with
  | .const d v => [c.setReg d v (1 + sz v)]
  | .move d s => [c.setReg d (R s) (1 + sz (R s))]
  | .add d a b => [c.setReg d (R a + R b) (1 + sz (R a) + sz (R b))]
  | .sub d a b => [c.setReg d (R a - R b) (1 + sz (R a) + sz (R b))]
  | .mul d a b => [c.setReg d (R a * R b) (1 + (sz (R a) + 1) * (sz (R b) + 1))]
  | .div d a b => [c.setReg d (R a / R b) (1 + (sz (R a) + 1) * (sz (R b) + 1))]
  | .mod d a b => [c.setReg d (R a % R b) (1 + (sz (R a) + 1) * (sz (R b) + 1))]
  | .load d a => [c.setReg d (R (R a)) (1 + sz (R a) + sz (R (R a)))]
  | .store a s =>
      [{ c with pc := c.pc + 1, regs := Function.update R (R a) (R s),
                cost := c.cost + 1 + sz (R a) + sz (R s) }]
  | .jmp tgt => [{ c with pc := tgt, cost := c.cost + 1 }]
  | .jlt a b tgt =>
      [{ c with pc := if R a < R b then tgt else c.pc + 1,
                cost := c.cost + 1 + sz (R a) + sz (R b) }]
  | .jeq a b tgt =>
      [{ c with pc := if R a = R b then tgt else c.pc + 1,
                cost := c.cost + 1 + sz (R a) + sz (R b) }]
  | .coin d =>
      [false, true].map fun b =>
        { c with pc := c.pc + 1, regs := Function.update R d (if b then 1 else 0),
                 qmem := invSqrt2 • c.qmem, cost := c.cost + 1 }
  | .gate g ctrl t =>
      let cs := ctrl.map R
      let tq := R t
      if g.nc = ctrl.length ∧ cs.Nodup ∧ tq ∉ cs ∧ tq ∉ c.measured then
        let tch := insert tq (c.touched ∪ cs.toFinset)
        [{ c with pc := c.pc + 1, qmem := applyGate g.mat cs tq c.qmem, touched := tch,
                  qubits := max c.qubits tch.card,
                  cost := c.cost + 1 + sz tq + (cs.map sz).sum }]
      else [c.crash]
  | .measure q d =>
      let tq := R q
      let tch := insert tq c.touched
      [false, true].map fun b =>
        { c with pc := c.pc + 1, regs := Function.update R d (if b then 1 else 0),
                 qmem := Finsupp.filter (fun s => decide (tq ∈ s) = b) c.qmem,
                 measured := insert tq c.measured, touched := tch,
                 qubits := max c.qubits tch.card, cost := c.cost + 1 + sz tq }
  | .newCircuit =>
      [{ c with pc := c.pc + 1, qmem := Finsupp.single ∅ 1, measured := ∅, touched := ∅,
                cost := c.cost + 1 }]
  | .halt =>
      let out := (List.range (R 0)).map fun i => R (i + 1)
      [{ c with status := .halted out,
                cost := c.cost + 1 + (out.map fun x => sz x + 1).sum }]

/-- A program is a finite list of instructions. -/
abbrev Program := List Instr

noncomputable def step (P : Program) (c : Conf) : List Conf :=
  match c.status with
  | .running =>
    match P[c.pc]? with
    | none => [c.crash]
    | some ins => stepInstr ins c
  | _ => [c]

/-- Initial configuration: `R 0` = number of input registers, `R (i+1)` = i-th input register. -/
noncomputable def initConf (inp : List ℕ) : Conf :=
  { pc := 0, regs := fun i => if i = 0 then inp.length else inp.getD (i - 1) 0,
    qmem := Finsupp.single ∅ 1, measured := ∅, touched := ∅, qubits := 0, cost := 0,
    status := .running }

/-- All branches after `n` instruction steps (finished branches stay). -/
noncomputable def iter (P : Program) (inp : List ℕ) : ℕ → List Conf
  | 0 => [initConf inp]
  | n + 1 => (iter P inp n).flatMap (step P)

/-! ## 3. Semantics -/

/-- Probability that the run finishes with a result satisfying `E`
(`none` = crash). Supremum over the number of instruction steps. -/
noncomputable def massOut (P : Program) (inp : List ℕ) (E : Option (List ℕ) → Prop) : ℝ≥0∞ :=
  ⨆ n, ((iter P inp n).map fun c =>
    match c.result with
    | some o => if E o then ENNReal.ofReal (wt c.qmem) else 0
    | none => 0).sum

/-- Probability of halting or crashing. -/
noncomputable def finishMass (P : Program) (inp : List ℕ) : ℝ≥0∞ := massOut P inp fun _ => True

/-- Expected total cost (= number of steps; bit operations, gates, measurements);
a run that never finishes contributes nothing to the supremum, so `finishMass = 1`
is needed separately. -/
noncomputable def expSteps (P : Program) (inp : List ℕ) : ℝ≥0∞ :=
  ⨆ n, ((iter P inp n).map fun c =>
    match c.result with
    | some _ => ENNReal.ofReal (wt c.qmem) * (c.cost : ℝ≥0∞)
    | none => 0).sum

/-- Every run with positive probability finishes within cost `T`. -/
def StepsAtMost (P : Program) (inp : List ℕ) (T : ℝ) : Prop :=
  ∀ n, ∀ c ∈ iter P inp n, 0 < wt c.qmem → (c.cost : ℝ) ≤ T

/-- Every run with positive probability uses at most `T` qubits in every circuit. -/
def QubitsAtMost (P : Program) (inp : List ℕ) (T : ℝ) : Prop :=
  ∀ n, ∀ c ∈ iter P inp n, 0 < wt c.qmem → (c.qubits : ℝ) ≤ T

/-- Las Vegas: finishes with probability one and never gives an incorrect output
(a crash is incorrect). -/
def LasVegas (P : Program) (inp : List ℕ) (good : List ℕ → Prop) : Prop :=
  finishMass P inp = 1 ∧ massOut P inp (fun o => ¬ ∃ l, o = some l ∧ good l) = 0

/-- Law of the decoded output; `none` collects crashes and undecodable outputs. -/
noncomputable def lawOf {α : Type} (P : Program) (inp : List ℕ) (dec : List ℕ → Option α) :
    Option α → ℝ≥0∞ :=
  fun a => massOut P inp fun o => o.bind dec = a

/-- Statistical distance (total variation, half the ℓ¹ distance). -/
noncomputable def tvd {α : Type} (p q : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' a, ((p a - q a) + (q a - p a))) / 2

/-! ## 4. Lattices in coordinates -/

variable {m : ℕ}

/-- Gram matrix over ℚ. -/
def Gq (G : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℚ := G.map (Int.cast)

def Gr (G : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℝ := G.map (Int.cast)

/-- The form `b(x, y)` on `Λ_ℚ = ℚ^m` (coordinates on the basis). -/
def bf (G : Matrix (Fin m) (Fin m) ℤ) (x y : Fin m → ℚ) : ℚ := x ⬝ᵥ (Gq G).mulVec y

/-- Norm `b(y,y)^{1/2}`; the argument is nonnegative for positive definite `G`. -/
noncomputable def vnorm (G : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℚ) : ℝ :=
  Real.sqrt ((bf G x x : ℚ) : ℝ)

/-- Positive definite integral Gram matrix (symmetric, positive definite, integer entries). -/
def IntGram (G : Matrix (Fin m) (Fin m) ℤ) : Prop := (Gr G).PosDef

/-- `x ∈ Λ`: integer coordinates. -/
def InLam (x : Fin m → ℚ) : Prop := ∀ i, ∃ z : ℤ, x i = z

/-- `x ∈ Λ♯`: `b(x, e_i) ∈ ℤ` for all basis vectors. -/
def InDual (G : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, ((Gq G).mulVec x) i = z

/-- Full-rank set in `Λ♯`. -/
def FullRankDual (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → Fin m → ℚ) : Prop :=
  LinearIndependent ℚ χ ∧ ∀ i, InDual G (χ i)

/-- The norm of a family: the largest norm of its members. -/
noncomputable def famNorm (G : Matrix (Fin m) (Fin m) ℤ) (χ : Fin m → Fin m → ℚ) : ℝ :=
  ⨆ i, vnorm G (χ i)

/-- Orthogonal summand of the lattice `L` (a subset of `ℚ^m`): a subgroup `P ⊆ L` with
`L = P ⊥ (L ∩ P^⊥)`. -/
def IsOrthSummandIn (G : Matrix (Fin m) (Fin m) ℤ) (L : Set (Fin m → ℚ))
    (P : Submodule ℤ (Fin m → ℚ)) : Prop :=
  (∀ x ∈ P, x ∈ L) ∧
    ∀ v ∈ L, ∃ p ∈ P, ∃ q ∈ L, (∀ p' ∈ P, bf G q p' = 0) ∧ v = p + q

/-- `P = P♯`, the dual taken inside the ℚ-span of `P`. -/
def IsUnimodular (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℚ)) : Prop :=
  ∀ y, (y ∈ Submodule.span ℚ (P : Set (Fin m → ℚ)) ∧ ∀ p ∈ P, ∃ z : ℤ, bf G y p = z) ↔ y ∈ P

/-- Indecomposable: nonzero, and its only orthogonal summands are 0 and itself. -/
def IsIndecomposable (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℚ)) : Prop :=
  P ≠ ⊥ ∧ ∀ Q : Submodule ℤ (Fin m → ℚ), IsOrthSummandIn G (P : Set (Fin m → ℚ)) Q → Q = ⊥ ∨ Q = P

/-- Unimodular summand of `Λ = ℤ^m`. -/
def IsUnimodSummand (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℚ)) : Prop :=
  IsOrthSummandIn G {x | InLam x} P ∧ IsUnimodular G P

def IsIndecUnimodSummand (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℚ)) : Prop :=
  IsUnimodSummand G P ∧ IsIndecomposable G P

/-- The subgroup generated by integer coordinate vectors. -/
def spanOf (B : List (Fin m → ℤ)) : Submodule ℤ (Fin m → ℚ) :=
  Submodule.span ℤ {x | ∃ v ∈ B, x = fun i => (v i : ℚ)}

def OrthSubs (G : Matrix (Fin m) (Fin m) ℤ) (P Q : Submodule ℤ (Fin m → ℚ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, bf G x y = 0

/-! ### Discrete Gaussian, trace, norm of `Σ⁻¹`, (Width).
`S` is the rational matrix of `Σ` on coordinates: `Σ x = S x`. -/

/-- `Σ` symmetric with respect to `b` and positive definite: `SᵀG = GS`, and `GS` is positive
definite (real matrix). -/
def SigmaOK (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  S.transpose * Gq G = Gq G * S ∧ ((Gq G * S).map (Rat.cast : ℚ → ℝ)).PosDef

/-- Matrix of `Σ⁻¹`. -/
noncomputable def SigInv (S : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℝ :=
  (S.map (Rat.cast : ℚ → ℝ))⁻¹

/-- Largest eigenvalue (Rayleigh quotient with respect to `b`) of the `b`-self-adjoint `A`. -/
noncomputable def lamMax (G : Matrix (Fin m) (Fin m) ℤ) (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧
    r = (x ⬝ᵥ (Gr G * A).mulVec x) / (x ⬝ᵥ (Gr G).mulVec x)}

/-- (Width): `(Tr Σ⁻¹)^{1/2} + (4 ln(8/ε) ‖Σ⁻¹‖)^{1/2} ≤ (2π)^{1/2}`. -/
def Width (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) : Prop :=
  Real.sqrt (Matrix.trace (SigInv S)) +
      Real.sqrt (4 * Real.log (8 / (ε : ℝ)) * lamMax G (SigInv S)) ≤ Real.sqrt (2 * Real.pi)

/-- Unnormalized `exp(-π b(y-c, Σ⁻¹(y-c)))` on `y ∈ Λ♯`, zero off `Λ♯`. -/
noncomputable def gaussW (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ)
    (c : Fin m → ℚ) (y : Fin m → ℚ) : ℝ :=
  if InDual G y then
    Real.exp (-Real.pi *
      (let d : Fin m → ℝ := fun i => ((y i : ℚ) : ℝ) - ((c i : ℚ) : ℝ)
       d ⬝ᵥ (Gr G * SigInv S).mulVec d))
  else 0

/-- `𝒟_{Λ♯,√Σ,c}` as a law on `Option (ℚ^m)` (`none` has mass 0). -/
noncomputable def gaussLaw (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ)
    (c : Fin m → ℚ) : Option (Fin m → ℚ) → ℝ≥0∞
  | none => 0
  | some y => ENNReal.ofReal (gaussW G S c y / ∑' z, gaussW G S c z)

/-- Data of a Gaussian sampling call: `Σ`, `c`, `ε`. -/
abbrev GaussData (m : ℕ) := Matrix (Fin m) (Fin m) ℚ × (Fin m → ℚ) × ℚ

/-- Hypotheses of Theorem 1.4(c) on `Σ, c, ε`. -/
def GaussOK (G : Matrix (Fin m) (Fin m) ℤ) (d : GaussData m) : Prop :=
  0 < d.2.2 ∧ d.2.2 ≤ 1 / 2 ∧ SigmaOK G d.1 ∧ Width G d.1 d.2.2

/-! ## 5. The bound T(m, β) -/

/-- `𝒯(m,β) = m^{4 log m + 4 log log 4m} β^{C_𝒯}`, `log = log₂`. -/
noncomputable def Tfun (C : ℝ) (m β : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * Real.logb 2 m + 4 * Real.logb 2 (Real.logb 2 (4 * m))) * (β : ℝ) ^ C

/-! ## 6. Claims -/

/-- Theorem 1.1. -/
theorem reading_thm_1_1 :
    ∃ (C : ℝ) (A : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ,
        (∃ V : Matrix (Fin m) (Fin m) ℤ, IsUnit V ∧ V.transpose * G * V = 1) →
        bitLen (inpGram m G) ≤ β →
        LasVegas A (inpGram m G)
          (fun l => ∃ U, decIntMat m l = some U ∧ IsUnit U ∧ U.transpose * G * U = 1) ∧
        expSteps A (inpGram m G) ≤ ENNReal.ofReal (Tfun C m β) ∧
        QubitsAtMost A (inpGram m G) (Tfun C m β) := sorry

/-- Theorem 1.4(a). -/
theorem reading_thm_1_4a :
    ∃ (C : ℝ) (A : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ, IntGram G → bitLen (inpGram m G) ≤ β →
        LasVegas A (inpGram m G)
          (fun l => ∃ χ, decRatVecs m l = some χ ∧ FullRankDual G χ ∧
            famNorm G χ ≤ 12 * (m : ℝ)) ∧
        expSteps A (inpGram m G) ≤ ENNReal.ofReal (Tfun C m β) ∧
        QubitsAtMost A (inpGram m G) (Tfun C m β) := sorry

/-- Theorem 1.4(b). -/
theorem reading_thm_1_4b :
    ∃ (C : ℝ) (A : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ, IntGram G →
      ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 2 →
      ∀ χ : Fin m → Fin m → ℚ, FullRankDual G χ → famNorm G χ ≤ 12 * (m : ℝ) →
      ∀ t : Fin m → ℚ,
        bitLen (inpGram m G ++ encRatVecs χ ++ encRatVec t ++ encRat ε) ≤ β →
        let inp := inpGram m G ++ encRatVecs χ ++ encRatVec t ++ encRat ε
        let close : (Fin m → ℤ) → Prop := fun v => vnorm G ((fun i => (v i : ℚ)) - t) < 1 / 2
        StepsAtMost A inp (Tfun C m β) ∧
        massOut A inp (fun o => ¬ ∃ l, o = some l ∧ ∃ r, decPointOrNone m l = some r ∧
          ∀ v, r = some v → close v) = 0 ∧
        (∀ v v', close v → close v' → v = v') ∧
        (∀ v, close v → ENNReal.ofReal (1 - (ε : ℝ)) ≤
          lawOf A inp (decPointOrNone m) (some (some v))) := sorry

/-- Theorem 1.4(c). -/
theorem reading_thm_1_4c :
    ∃ (C : ℝ) (A : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ, IntGram G →
      ∀ χ : Fin m → Fin m → ℚ, FullRankDual G χ → famNorm G χ ≤ 12 * (m : ℝ) →
      ∀ d : GaussData m, GaussOK G d →
        bitLen (inpGram m G ++ encRatVecs χ ++ encRatMat d.1 ++ encRatVec d.2.1 ++
          encRat d.2.2) ≤ β →
        let inp := inpGram m G ++ encRatVecs χ ++ encRatMat d.1 ++ encRatVec d.2.1 ++
          encRat d.2.2
        StepsAtMost A inp (Tfun C m β) ∧ QubitsAtMost A inp (Tfun C m β) ∧
        tvd (lawOf A inp (decRatVec m)) (gaussLaw G d.1 d.2.1) ≤ ENNReal.ofReal (d.2.2 : ℝ) :=
  sorry

/-- Theorem 1.4(d). -/
theorem reading_thm_1_4d :
    ∃ (C : ℝ) (A : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ, IntGram G →
      ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 2 →
      ∀ χ : Fin m → Fin m → ℚ, FullRankDual G χ → famNorm G χ ≤ 12 * (m : ℝ) →
        bitLen (inpGram m G ++ encRatVecs χ ++ encRat ε) ≤ β →
        let inp := inpGram m G ++ encRatVecs χ ++ encRat ε
        StepsAtMost A inp (Tfun C m β) ∧ QubitsAtMost A inp (Tfun C m β) ∧
        massOut A inp (fun o => ¬ ∃ l, o = some l ∧ ∃ L, decSummands m l = some L ∧
          (∀ i j (hi : i < L.length) (hj : j < L.length),
            IsUnimodSummand G (spanOf (L[i])) ∧
            (i ≠ j → OrthSubs G (spanOf (L[i])) (spanOf (L[j]))))) = 0 ∧
        ENNReal.ofReal (1 - (ε : ℝ)) ≤
          massOut A inp (fun o => ∃ l, o = some l ∧ ∃ L, decSummands m l = some L ∧
            {P | ∃ B ∈ L, P = spanOf B} = {P | IsIndecUnimodSummand G P}) := sorry

/-- Decoder for Corollary 1.5(b): the output lists the integers `b(y, e_i)`; `y = G⁻¹ n`. -/
noncomputable def decPairing (G : Matrix (Fin m) (Fin m) ℤ) (l : List ℕ) :
    Option (Fin m → ℚ) :=
  (decIntVec m l).map fun n => (Gq G)⁻¹.mulVec (fun i => (n i : ℚ))

/-- Input of `𝒜₁`: Gram matrix, `Σ`, `c`, `ε`, then the advice string `χ`. -/
def inpA1 (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (d : GaussData m) (adv : List ℕ) : List ℕ :=
  inpGram m G ++ encRatMat d.1 ++ encRatVec d.2.1 ++ encRat d.2.2 ++ adv

/-- A call of `𝒜₁` that satisfies the hypotheses of the corollary. -/
def ValidCall (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (β : ℕ) (d : GaussData m) : Prop :=
  GaussOK G d ∧ bitLen (inpA1 m G d []) ≤ β

/-- Corollary 1.5. The joint law of `χ` and of a history of executions of `𝒜₁`
is the product (independent fresh randomness, Convention A.9). -/
theorem reading_cor_1_5 :
    ∃ (C : ℝ) (k : ℕ) (A0 A1 : Program), ∀ (m : ℕ), 1 ≤ m → ∀ (β : ℕ), 2 ≤ β →
      ∀ G : Matrix (Fin m) (Fin m) ℤ, IntGram G → bitLen (inpGram m G) ≤ β →
        -- (a)
        (finishMass A0 (inpGram m G) = 1 ∧
         expSteps A0 (inpGram m G) ≤ ENNReal.ofReal (Tfun C m β) ∧
         QubitsAtMost A0 (inpGram m G) (Tfun C m β) ∧
         massOut A0 (inpGram m G) (fun o => ¬ ∃ l, o = some l ∧ bitLen l ≤ k * β ^ k) = 0) ∧
        -- (b)
        (∀ adv : List ℕ, 0 < massOut A0 (inpGram m G) (fun o => o = some adv) →
          (∀ d : GaussData m, ValidCall m G β d →
            StepsAtMost A1 (inpA1 m G d adv) (Tfun C m β) ∧
            QubitsAtMost A1 (inpA1 m G d adv) (Tfun C m β) ∧
            massOut A1 (inpA1 m G d adv) (fun o => ¬ ∃ l, o = some l ∧
              (decPairing G l).isSome ∧ bitLen l ≤ k * β ^ k) = 0) ∧
          (∀ (hist : List (GaussData m × Option (Fin m → ℚ))),
            (∀ h ∈ hist, ValidCall m G β h.1) →
            ∀ d : GaussData m, ValidCall m G β d →
            let joint : List (GaussData m × Option (Fin m → ℚ)) → ℝ≥0∞ := fun H =>
              massOut A0 (inpGram m G) (fun o => o = some adv) *
                (H.map fun h => lawOf A1 (inpA1 m G h.1 adv) (decPairing G) h.2).prod
            0 < joint hist →
            tvd (fun r => joint (hist ++ [(d, r)]) / joint hist) (gaussLaw G d.1 d.2.1) ≤
              ENNReal.ofReal (d.2.2 : ℝ))) := sorry


/-! # Ambiguities and choices (reader B)

**Lattices.** Every lattice is taken in coordinates on a basis: `Λ = ℤ^m ⊂ ℚ^m`, form `b(x,y) = xᵀGy`,
`G` an integer positive definite symmetric matrix (`IntGram`, via `Matrix.PosDef` over ℝ). This loses nothing
(every lattice has a basis; algorithms get Gram matrices, Appendix A.1). `Λ♯ = {x : Gx ∈ ℤ^m}`; "integral" =
`G` has integer entries; the unimodular case is `P = P♯` (`IsUnimodular`, dual inside the ℚ-span). Norm
`vnorm = sqrt(b(x,x))`, the radicand is a nonnegative rational for positive definite `G`, so no junk.
Full-rank set: `m` ℚ-linearly independent vectors; norm = `⨆ i`, nonempty since `m ≥ 1`.
Orthogonal summand / unimodular summand / indecomposable follow Definition 1.2 literally (subgroups = ℤ-submodules
of `ℚ^m`; `L = P ⊥ (L ∩ P^⊥)`); indecomposable includes `P ≠ 0`. In 1.4(d) a summand is output by a ℤ-generating
list (integer coordinates); "list consists of all indecomposable unimodular summands" = the set of spans of the
list equals the set of all indecomposable unimodular summands (as subgroups). Pairwise orthogonality is
required of entries at different positions, always (not only with probability 1 - ε).

**Representation (A.1, Cor 1.5(b)).** Vectors of `Λ_ℚ` (t, χ_i, v, outputs of 1.4(a),(c)) are given by rational
coordinates on the basis. In Cor 1.5(b) the output is the integer vector `(b(y,e_i))_i` (`decPairing`, `y = G⁻¹n`).
Integers are 2 registers (sign, magnitude), rationals 3 (sign, magnitude, denominator; unreduced outputs are
accepted by the decoders, denominator 0 is not). Input `β` bound: `bitLen` = sum over registers of
`max 1 (bit length)`, over the whole input listed in each theorem (including `m`, χ, t, ε, Σ, c as the paper's
"input"). Under this count `β ≥ m²`, so polynomial overheads in `m` are absorbed by `β^{C_T}`; delimiters are free,
which makes the hypothesis `bitLen ≤ β` mildly easier to satisfy than a prefix-free count by a constant factor
only. For Cor 1.5(b) the bit bound covers G, Σ, c, ε only; χ is appended, of poly(β) bits (as 1.5(a) says).
The algorithm never receives `β` (only a bound for the analysis); ε is an input in (b)-(d) and Cor 1.5.

**Algorithm model (A.8).** Fixed finite gate set `{X, H, CH, CNOT, CCX, diag(1,1,1,e^{2πi/16}) and its inverse}`:
all entries algebraic, closed under inverses, contains the six gates the paper lists. Universality is not
asserted in the file (true for this set, since H, CNOT, and a controlled phase of angle π/8 are present); the
paper's set may be larger, and the paper says other sets only change the constants. A circuit's gates are
applied to qubit numbers read from classical registers (classical addressing only, no quantum random access).
Classical part: a RAM with natural-number registers and indirect addressing, with logarithmic cost per
instruction: `add/sub` cost the bit lengths of the operands, `mul/div/mod` schoolbook cost
`(size a + 1)(size b + 1)`, reading or writing indirectly costs the address length. Hence steps are bit operations
up to constants; no free big-number arithmetic. Random bits: `coin`, fair. Quantum: gates, single-qubit
measurement in the computational basis with the outcome written to a register, classical control by jumps,
`newCircuit` (fresh |0⟩ qubits, forget the old circuit; the paper runs each circuit on fresh qubits). A measured
qubit may afterwards only be a control (else the run crashes, which counts as incorrect output / failure to
return). Registers hold the input as `R 0` = number of registers, `R 1..` = input. Output = `R 1..R (R 0)` at
`halt` (cost of writing it is charged). Falling off the program is a crash. No post-selection: every branch of
every measurement and coin has its weight counted; there is no discarding.
Semantics: the machine is run as a list of branches (classical configuration plus unnormalised quantum vector,
whose squared norm is the probability of the branch). `iter n` = branches after n instructions; finished
branches persist. `massOut E` = sup over n of the weight of finished branches whose result satisfies `E`
(= probability). Expected steps `expSteps` = sup over n of Σ weight·cost over finished branches (expectation over
coins and measurement outcomes; the input is fixed and the claims quantify it universally, so it is worst case over
inputs, expectation over the algorithm's randomness); runs that never finish contribute nothing to `expSteps` but
`LasVegas` also demands `finishMass = 1`, so the expectation is genuine. Every instruction costs ≥ 1, hence
`StepsAtMost` (every positive-weight branch has cost ≤ T at every time) forces termination within T. `LasVegas` =
finishes with probability 1 and probability of an output not satisfying the correctness predicate is 0; a Las Vegas
algorithm here has no 'fail' output (it loops instead). Number of qubits = the largest number of distinct qubits
touched by gates or measurements within one circuit; it is asked to be ≤ T on every positive-weight branch (worst
case, not on average). In 1.4(b) the paper only bounds steps; qubits ≤ steps anyway.
Model too strong? No arbitrary unitaries, no real numbers, no QRAM, no free arithmetic, no post-selection.
Too weak? The RAM can simulate any polynomial-time Turing machine with polynomial overhead, gates are those
of the paper; overhead is polynomial in the input bit length ≤ β^{O(1)} and in m ≤ β, absorbed by `β^{C_T}` for the
claims through the constant, though not through the exact exponent of m (an honest uncertainty, same as in the paper).
The expected number of steps is for the whole algorithm including classical construction of circuits.

**T(m,β) and C_T.** `Tfun C m β = m^(4 log₂ m + 4 log₂ log₂ (4m)) · β^C` with real powers. `m ≥ 1` is assumed
everywhere (the paper's `m ≥ 1`; for `m = 1` the exponent is `0 + 4·1 = 4` since log₂ 4 = 2, log₂ 2 = 1; but 1^x = 1
anyway). Theorem 1.1 does not print `m ≥ 1`; I assume it as in Theorem 1.4. `log₂ (4m) ≥ 2` and `log₂ m ≥ 0`
so no junk from `Real.logb` of numbers ≤ 1 arises. `C_T` is existentially quantified per theorem, before the
algorithm and before all inputs. The paper has one constant for all; since T is monotone in `C` for `β ≥ 1`, the
maximum of the six constants works, so the per-theorem existential is equivalent. `β ≥ 2` and `bitLen ≤ β`: the claim
is for every `β ≥ 2` bounding the input length. Exponent `4 log m + 4 log log 4m` read from the PDF
(the text extraction garbles it); the bound `12 m` is the norm bound printed as "12 m" (checked against Remark 1.6(a),
"factor 12"), not ½m.

**Quantifiers.** One algorithm (program) for all `m, β, Λ, ε, Σ, c, χ, t`: `∃ C A, ∀ m β G ...`. Inputs are
quantified outside the probability and the expectation (worst-case input). Probabilities and expectations are over
the algorithm's own randomness and measurements. In (b) the "unique, and returned with probability at least 1-ε"
is stated for every `v` with `‖v - t‖ < 1/2`; "returns a point with ‖v-t‖<1/2 or none" is required with
probability one of every output (an output not of this form has probability 0); uniqueness is stated as a conjunct.
In (c) and Cor 1.5(b), "within statistical distance ε" = total variation `½ Σ |p - q| ≤ ε` (the ℓ¹ convention
would double it; Fact A.10(c) uses this one), computed on `Option ℚ^m` where `none` collects crashes and
undecodable outputs and has target mass 0, so invalid outputs count against the distance.
Target `D_{Λ♯,√Σ,c}`: on `y ∈ Λ♯` mass ∝ `exp(-π b(y-c, Σ⁻¹(y-c)))`, normalised by a `tsum` over `ℚ^m` of the
function that is 0 off `Λ♯` (summable in reality; junk only if the sum diverged or vanished, neither occurs).
`Σ` is a rational matrix on the basis coordinates (`Σ x = S x`); symmetric w.r.t. `b` ⇔ `SᵀG = GS`; positive
definite ⇔ `GS` positive definite. `Σ⁻¹` is the real matrix inverse (exists, since `GS` and `G` positive definite).
`Tr Σ⁻¹` = matrix trace (basis independent). `‖Σ⁻¹‖` = largest eigenvalue = sup of the `b`-Rayleigh quotient
(`lamMax`, sSup over a nonempty bounded set; junk 0 only if unbounded, which does not occur). `(Width)`: `Real.sqrt`
arguments are nonnegative (`ln(8/ε) ≥ ln 16 > 0`, trace and norm of a positive operator ≥ 0), `ln` is `Real.log`,
`ε` cast from ℚ, `0 < ε ≤ 1/2` so `8/ε` is never division by zero.
Cor 1.5: `𝒜₀` is not required to output a correct χ (the paper states no property of χ by itself), only expected
steps, qubits, halting with probability one and `poly(β)` bits (`≤ k β^k`, `k` an absolute constant chosen before
the algorithms). `𝒜₁` gets χ appended to its input. "Conditionally on χ and on all previous executions of 𝒜₁":
modelled by the explicit joint law of (χ, results of earlier calls) = `law(χ) · Π law(call_j | χ)`, i.e. independence
by Convention A.9 (fresh random bits and qubits; a machine run depends only on its input), and the conclusion is the
total variation distance of the conditional law of the next call's result, for every χ with positive probability and
every history of valid earlier calls with positive joint probability, for every valid next call. As the joint law is a
product, that conditional equals the law of 𝒜₁ on (input, χ); the claim thus has real content only through the
quantifier over every χ that 𝒜₀ outputs with positive probability. Previous calls may have other Σ, c, ε.
Valid calls: hypotheses of 1.4(c) (the full-rank set is not an input for the corollary).

**Where junk could arise.** ℕ subtraction: only inside the machine's `sub` and in `i - 1` for registers (harmless;
model semantics, truncated subtraction is a classical bit operation); `1 - ε` is a real subtraction. Division by 0
in the machine (`div`, `mod`) gives 0 and `a`, harmless to claims. `ENNReal` division: `joint hist` is positive
and ≤ 1 there. `m = 1`: nothing breaks, see above. Real.sqrt of negative: not reachable.
Theorem 1.1: hypothesis "G is a Gram matrix of a lattice isometric to ℤ^m" is `∃ V ∈ GL_m(ℤ), VᵀGV = 1`.
Output `U ∈ GL_m(ℤ)` is `IsUnit U` in the matrix ring; "UᵀGU = I".
-/

end ReaderLat1B
