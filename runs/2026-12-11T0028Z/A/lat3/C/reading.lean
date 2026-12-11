import Mathlib

/-!
Blind reading of "A converse of the dual attack, and a quantum equivalence of SIVP and LWE
at small noise rates" (paper 3, run 2026-12-11T0028Z, reader C).

Part 0: numerics. Part 1: lattices, SIVP, LWE. Part 2: Gaussians, rounding, distinguishers.
Part 3: gate sets, circuits, state-vector semantics. Part 4: classical step machines with
circuit generation (the quantum algorithm model). Part 5: the three claims.
-/

namespace ReaderLat3C

open MeasureTheory

noncomputable section

/-! ## Part 0. Numerics -/

/-- Euclidean squared norm of a real vector of dimension `n`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Euclidean norm `‖x‖` (paper: `‖·‖`). Junk-free here since the argument is a sum of squares. -/
def eNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (sqNorm x)

/-- Standard dot product `⟨x, y⟩`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- Binary logarithm `log = log₂` (paper). Mathlib's `Real.logb 2` is used; `log 0 = 0` is junk. -/
def log2 (x : ℝ) : ℝ := Real.logb 2 x

/-- Natural logarithm `ln = log_e` (paper). -/
def ln (x : ℝ) : ℝ := Real.log x

/-- Number of binary digits of a natural number (bit length of a natural). -/
def bitLenNat (m : ℕ) : ℕ := Nat.size m

/-- Bit length of a rational number: bits of numerator, bits of denominator, one sign bit. -/
def bitLenRat (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den + 1

/-- Bit length of a rational vector: sum of bit lengths of its entries. -/
def bitLenVec {n : ℕ} (x : Fin n → ℚ) : ℕ := ∑ i, bitLenRat (x i)

/-- Bit length of a rational matrix: sum of bit lengths of its entries. -/
def bitLenMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℕ := ∑ i, ∑ j, bitLenRat (B i j)

/-! ## Part 1. Lattices, dual lattices, problems -/

/-- The real matrix of a rational basis `B`. -/
def realMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  B.map (fun q => (q : ℝ))

/-- The lattice `L = B ℤⁿ ⊂ ℝⁿ` for a basis `B` (paper: `BZⁿ`). -/
def latticeOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  {x | ∃ z : Fin n → ℤ, x = (realMat B).mulVec (fun i => (z i : ℝ))}

/-- The dual lattice `L* = {w : ⟨w, x⟩ ∈ ℤ for all x ∈ L}` (paper: `X*`). -/
def dualLat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℝ) :=
  {w | ∀ x ∈ latticeOf B, ∃ k : ℤ, dot w x = (k : ℝ)}

/-- The `q`-ary lattice `Λ^⊥(A) = {z ∈ ℤᵐ : A z = 0 mod q}` for `A ∈ ℤ_q^{n×m}`,
    represented with `A` having integer entries in `[0, q)` (as in SIS). -/
def qaryPerp {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin m) ℤ) : Set (Fin m → ℤ) :=
  {z | ∀ i : Fin n, (∑ j, A i j * z j) % (q : ℤ) = 0}

/-- An instance of SIVP in rank `n`: a rational nonsingular basis (the lattice is `latticeOf B`).
    Rank `n` means the basis is `n × n` (only full-rank instances, Section 1.2). -/
structure SIVPInstance (n : ℕ) where
  basis : Matrix (Fin n) (Fin n) ℚ
  nonsing : basis.det ≠ 0

/-- A solution of SIVP_γ: `n` linearly independent vectors of `L` of norm at most `γ λ_n(L)`,
    where `λ_n(L)` is the `n`-th successive minimum. We express "norm at most `γ λ_n`" as
    "norm at most `γ r` for `r = λ_n`" with `λ_n` given as the infimum of radii `r` for which
    `n` independent lattice vectors of norm ≤ r exist. -/
def succMin {n : ℕ} (L : Set (Fin n → ℝ)) (i : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ v : Fin i → (Fin n → ℝ), (∀ j, v j ∈ L ∧ eNorm (v j) ≤ r) ∧
      LinearIndependent ℝ v}

/-- Solution of SIVP_γ for lattice `L` of rank `n`: `n` linearly independent vectors of `L`,
    each of norm at most `γ λ_n(L)`. -/
def IsSIVPSolution {n : ℕ} (γ : ℝ) (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → (Fin n → ℝ)) :
    Prop :=
  (∀ j, v j ∈ latticeOf B ∧ eNorm (v j) ≤ γ * succMin (latticeOf B) n) ∧
    LinearIndependent ℝ v

/-- A solution of SIVP_γ within the "solves with probability at least `p`" convention:
    an algorithm (here any function on instances returning a list of vectors) solves SIVP_γ
    in rank `n` with probability at least `p` on an instance family `I` if for every instance
    the output is a solution with probability at least `p`. The probability is the discrete
    probability of the algorithm's output distribution; see `QAlg.solvesWithProb`. -/
def sivpSolvesOnInstance {n : ℕ} (γ : ℝ) (B : Matrix (Fin n) (Fin n) ℚ)
    (out : Fin n → (Fin n → ℝ)) : Prop :=
  IsSIVPSolution γ B out

/-! ## Part 2. Gaussians, rounding, distinguishers -/

/-- Unnormalized Gaussian weight `ρ_s(x) = exp(-π‖x‖²/s²)` (paper, Section 1.3). -/
def rhoW {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : ℝ := Real.exp (-Real.pi * sqNorm x / s ^ 2)

/-- Continuous Gaussian `ν_s` of width `s` on `ℝⁿ`: the probability measure with density
    proportional to `ρ_s` (paper: density `s^{-r} ρ_s`, standard deviation `s/√(2π)`). -/
def gaussMeas (n : ℕ) (s : ℝ) : Measure (Fin n → ℝ) :=
  (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (rhoW s x)) ⁻¹ •
    (volume : Measure (Fin n → ℝ)).withDensity (fun x => ENNReal.ofReal (rhoW s x))

/-- Rounding of a real to the grid `2⁻ᵖℤ / ℤ`: the reduced value `frac(r) ∈ [0,1)` is rounded
    to the nearest multiple of `2⁻ᵖ`, ties upward, and reduced modulo 1. Returned as an index
    `j ∈ {0, …, 2ᵖ-1}` meaning the point `j / 2ᵖ`. -/
def roundGrid (p : ℕ) (r : ℝ) : ℕ :=
  (⌊Int.fract r * (2 : ℝ) ^ p + 1 / 2⌋).toNat % 2 ^ p

/-- Coordinates `B⁻¹ z` of a point `z ∈ ℝⁿ/L` in the basis `B`, rounded to the grid. -/
def gridOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) (z : Fin n → ℝ) : Fin n → ℕ :=
  fun i => roundGrid p ((realMat B)⁻¹.mulVec z i)

/-! ## Part 3. Gate sets and circuits (state-vector semantics) -/

/-- Basis states of `N` qubits. -/
abbrev Basis (N : ℕ) := Fin N → Bool

/-- A gate of arity `k` with exact complex matrix (finite gate set of Section 2.1). -/
abbrev GateK := Σ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ

/-- Unitarity of a square complex matrix. -/
def IsUnitaryM {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U.conjTranspose * U = 1

/-- Index `∑ t bit(x(qs t)) 2^t` of the `k` qubits `qs` in the basis state `x`. -/
def regIndex {N k : ℕ} (x : Basis N) (qs : Fin k → Fin N) : Fin (2 ^ k) :=
  ⟨(∑ t : Fin k, if x (qs t) then 2 ^ (t : ℕ) else 0) % 2 ^ k,
    Nat.mod_lt _ (pow_pos (by norm_num) k)⟩

/-- Basis state `x` with the `k` qubits `qs` replaced by the bits of `j`. Assumes `qs` injective
    (enforced by well-formedness of circuits). -/
def setReg {N k : ℕ} (x : Basis N) (qs : Fin k → Fin N) (j : Fin (2 ^ k)) : Basis N :=
  fun q => if h : ∃ t, qs t = q then (j : ℕ).testBit (Classical.choose h : Fin k) else x q

/-- Apply a `k`-qubit unitary `U` on qubits `qs` to a state `ψ` (amplitudes on basis states). -/
def applyGate {N k : ℕ} (U : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (qs : Fin k → Fin N)
    (ψ : Basis N → ℂ) : Basis N → ℂ :=
  fun x => ∑ j : Fin (2 ^ k), U (regIndex x qs) j * ψ (setReg x qs j)

/-- Instructions of a circuit on `N` qubits: a gate from the gate set with its qubit list
    (injectivity is part of well-formedness), or a measurement of a qubit (it does not change
    the unitary part `D°`). -/
inductive Instr (N : ℕ) : Type
  | gate (g : GateK) (qs : Fin g.1 → Fin N) : Instr N
  | meas (q : Fin N) : Instr N

/-- Apply an instruction of a circuit on `M` qubits to a state on `N` qubits through the
    qubit map `f : Fin M → Fin N` (used to embed `D°` into a larger circuit). -/
def applyInstr {M N : ℕ} (f : Fin M → Fin N) : Instr M → (Basis N → ℂ) → (Basis N → ℂ)
  | .gate g qs, ψ => applyGate g.2 (fun t => f (qs t)) ψ
  | .meas _, ψ => ψ

/-- Unitary part `D°` of a list of instructions, applied through `f` (measurements dropped). -/
def runCirc {M N : ℕ} (f : Fin M → Fin N) (c : List (Instr M)) (ψ : Basis N → ℂ) :
    Basis N → ℂ :=
  c.foldl (fun φ i => applyInstr f i φ) ψ

/-- Inverse of `D°` as a list of instructions: reversed order, each gate replaced by its
    conjugate transpose (the inverse is again in the gate set, by admissibility). -/
def invCirc {M : ℕ} (c : List (Instr M)) : List (Instr M) :=
  (c.filter (fun i => match i with | .gate _ _ => true | .meas _ => false)).reverse.map
    (fun i => match i with
      | .gate g qs => .gate ⟨g.1, g.2.conjTranspose⟩ qs
      | .meas q => .meas q)

/-- A distinguisher with `p` bits of precision for dimension `n`: a circuit without quantum
    advice on `M` qubits, an input register of `n·p` qubits (bit `j` of coordinate `i` on
    qubit `inReg (finProdFinEquiv (i, j))`-style order, see `inputBasis`), and an output qubit. -/
structure Dist (n p : ℕ) where
  M : ℕ
  circ : List (Instr M)
  inReg : Fin (n * p) → Fin M
  outQ : Fin M

/-- The basis state encoding a grid point `g ∈ (2⁻ᵖℤ/ℤ)ⁿ` (given as indices `g i < 2ᵖ`) on the
    input register: input qubit `inReg t` carries bit `j` of `g i` where `t ↔ (i, j)`
    via `finProdFinEquiv` (`t = j + p·i`); all other qubits are `|0⟩`. -/
def inputBasis {n p : ℕ} (D : Dist n p) (g : Fin n → ℕ) : Basis D.M :=
  fun q => if h : ∃ t, D.inReg t = q then
      (g (finProdFinEquiv.symm (Classical.choose h)).1).testBit
        (finProdFinEquiv.symm (Classical.choose h)).2.val
    else false

/-- Acceptance probability of a distinguisher on a grid point `g`: run `D°` on the input basis
    state (all other qubits `|0⟩`) and take the Born probability that the output qubit is `1`.
    (Measurements at the end of `D` have the same joint distribution as those of `D°`.) -/
def acc {n p : ℕ} (D : Dist n p) (g : Fin n → ℕ) : ℝ :=
  ∑ x : Basis D.M, if x D.outQ = true then
    Complex.normSq (runCirc id D.circ (fun y => if y = inputBasis D g then 1 else 0) x)
    else 0

/-- Average acceptance over the uniform grid point of `(2⁻ᵖℤ/ℤ)ⁿ`. -/
def uniformAcc {n p : ℕ} (D : Dist n p) : ℝ :=
  (1 / ((2 : ℝ) ^ p) ^ n) * ∑ g : Fin n → Fin (2 ^ p), acc D (fun i => (g i : ℕ))

/-- Advantage of a distinguisher with `p` bits of precision at width `τ` (Section 5.1): the
    absolute difference between the acceptance probability at `z ∼ ν_τ` (mod `L`, coordinates
    rounded to the grid) and at a uniform grid point. `τ = √(τ²)`, `τ² > 0` rational. -/
def advantage {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (tau2 : ℚ) (D : Dist n p) : ℝ :=
  |(∫ z, acc D (gridOf B p z) ∂(gaussMeas n (Real.sqrt (tau2 : ℝ)))) - uniformAcc D|

/-! ## Gate sets (admissibility, Section 2.1) -/

/-- Hadamard, NOT, controlled-NOT and Toffoli as exact matrices (on `1, 1, 2, 3` qubits). -/
def hGate : GateK := ⟨1, (1 / Real.sqrt 2 : ℝ) •
  !![(1 : ℂ), 1; 1, -1]⟩
def xGate : GateK := ⟨1, !![(0 : ℂ), 1; 1, 0]⟩
def cxGate : GateK := ⟨2, !![(1 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]⟩
def ccxGate : GateK := ⟨3, Matrix.of fun i j =>
  if i = j then (if (i : ℕ) = 6 ∨ (i : ℕ) = 7 then 0 else 1)
  else if ((i : ℕ) = 6 ∧ (j : ℕ) = 7) ∨ ((i : ℕ) = 7 ∧ (j : ℕ) = 6) then 1 else 0⟩

/-- Gate set admissibility: finite (a `Finset`), unitary gates, containing H, NOT, CNOT,
    Toffoli, closed under inverses (conjugate transpose), and universal: on every number
    `N ≥ 2` of qubits every unitary is approximated entrywise, up to a global phase, within any
    `ε > 0` by a gate word from `G`. -/
structure AdmissibleGates where
  G : Finset GateK
  unitary : ∀ g ∈ G, IsUnitaryM g.2
  hasH : hGate ∈ G
  hasX : xGate ∈ G
  hasCX : cxGate ∈ G
  hasCCX : ccxGate ∈ G
  invClosed : ∀ g ∈ G, (⟨g.1, g.2.conjTranspose⟩ : GateK) ∈ G
  universal : ∀ N : ℕ, 2 ≤ N → ∀ U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
    IsUnitaryM U → ∀ ε : ℝ, 0 < ε → ∃ c : List (Instr N), (∀ i ∈ c, match i with
        | .gate g _ => g ∈ G
        | .meas _ => False) ∧
      ∃ θ : ℝ, ∀ x y : Fin N → Bool,
        ‖(Complex.exp (θ * Complex.I)) * U x y
          - (fun ψ => runCirc id c ψ) (fun z => if z = y then 1 else 0) x‖ < ε

/-! ## Part 4. Quantum algorithms with circuit generation (Section 2.1) -/

/-- The circuit `D` given to an algorithm, without its input/output registers: its number of
    qubits `M` and instructions. Algorithms only see `D` through coherent calls, so their
    own computation never reads `circ`. Size of `D` = `M + circ.length`. -/
structure OracleCirc where
  M : ℕ
  circ : List (Instr M)

/-- Size of a circuit `D` (qubits, gates, measurements). -/
def OracleCirc.size (D : OracleCirc) : ℕ := D.M + D.circ.length

/-- Items of an algorithm's circuit on `N` qubits: a plain instruction, or a coherent call to
    `D°` (or to its inverse when `inv = true`) on the qubit list `qs` (which must have length
    `D.M`, be duplicate-free; ill-formed calls give zero amplitude to every outcome). -/
inductive Item (N : ℕ) : Type
  | ins (i : Instr N) : Item N
  | call (inv : Bool) (qs : List (Fin N)) : Item N

/-- One step of an algorithm: finish with an output (a rational vector, or `none` for failure),
    take a fair random bit (a coin), or generate a circuit on `N` qubits whose output register
    is the list `outs : Fin k → Fin N` (measured at the end) and run it. -/
inductive Action : Type
  | done (out : Option (List ℚ)) : Action
  | coin : Action
  | circ (N k : ℕ) (outs : Fin k → Fin N) (items : List (Item N)) : Action

/-- Coherent calls among the items of a circuit. -/
def numCalls {N : ℕ} (items : List (Item N)) : ℕ :=
  (items.filter (fun it => match it with | .call _ _ => true | .ins _ => false)).length

/-- Cost of an action (paper: a qubit preparation, gate, measurement or read/write is one step;
    a coherent call costs `size(D)` for copying `D°`; a coin costs one step; output writing is
    not charged, a declared simplification). -/
def Action.cost (D : OracleCirc) : Action → ℕ
  | .done _ => 0
  | .coin => 1
  | .circ N _ _ items =>
      N + (items.map (fun it : Item N => match it with | .ins _ => 1 | .call _ _ => D.size)).sum

/-- Apply one item to a state on `N` qubits (`none` if ill-formed). -/
def applyItem (D : OracleCirc) {N : ℕ} : Item N → (Basis N → ℂ) → Option (Basis N → ℂ)
  | .ins (.gate g qs), ψ =>
      if Function.Injective qs then some (applyGate g.2 qs ψ) else none
  | .ins (.meas _), ψ => some ψ
  | .call inv qs, ψ =>
      if h : qs.length = D.M ∧ qs.Nodup then
        some (runCirc (fun i => qs.get (Fin.cast h.1.symm i))
          (if inv then invCirc D.circ else D.circ) ψ)
      else none

/-- Apply a list of items in order; `none` if some item is ill-formed. -/
def runItems (D : OracleCirc) {N : ℕ} (items : List (Item N)) (ψ : Basis N → ℂ) :
    Option (Basis N → ℂ) :=
  items.foldl (fun acc it => acc.bind (applyItem D it)) (some ψ)

/-- The all-zero basis state on `N` qubits. -/
def zeroBasis (N : ℕ) : Basis N → ℂ := fun y => if y = fun _ => false then 1 else 0

/-- Born probability of the output-register outcome `o` for a circuit (items on `N` qubits,
    started in `|0…0⟩`), after all items (measurements at the end, unitary part only). -/
def outcomeProb (D : OracleCirc) {N k : ℕ} (outs : Fin k → Fin N) (items : List (Item N))
    (o : Fin k → Bool) : ℝ :=
  match runItems D items (zeroBasis N) with
  | none => 0
  | some ψ => ∑ x : Basis N, if (∀ j, x (outs j) = o j) then Complex.normSq (ψ x) else 0

/-- An algorithm: a step function on histories (`List Bool`: encoded parameters, then coins
    and outcome bits so far), computed by a polynomial-time Turing machine (Mathlib's
    `TM2ComputableInPolyTime`, with output encoding `eb`). This is the uniformity requirement;
    the machine's time bound is the classical running time of each step. -/
structure QAlg where
  step : List Bool → Action
  eb : Action → List Bool
  eb_inj : Function.Injective eb
  tm : Turing.TM2ComputableInPolyTime (fun h : List Bool => h) eb step

/-- Halting within `T` steps on every branch (all coins and all outcome strings). -/
def halts (A : QAlg) : ℕ → List Bool → Prop
  | 0, _ => False
  | T + 1, h =>
      match A.step h with
      | .done _ => True
      | .coin => halts A T (h ++ [true]) ∧ halts A T (h ++ [false])
      | .circ _ k _ _ => ∀ o : Fin k → Bool, halts A T (h ++ List.ofFn o)

/-- Probability that the output satisfies `good`, over all branches (fuel `T`). Coins are fair;
    circuits branch over their output outcomes with Born probabilities. -/
def goodProb (A : QAlg) (D : OracleCirc) (good : Option (List ℚ) → Bool) :
    ℕ → List Bool → ℝ
  | 0, _ => 0
  | T + 1, h =>
      match A.step h with
      | .done out => if good out then 1 else 0
      | .coin => (goodProb A D good T (h ++ [true]) + goodProb A D good T (h ++ [false])) / 2
      | .circ _ k outs items =>
          ∑ o : Fin k → Bool, outcomeProb D outs items o * goodProb A D good T (h ++ List.ofFn o)

/-- Worst-case running time over all branches with fuel `T`: the TM time of each step
    (`tm.time` evaluated at the history length) plus the cost of the action. -/
def worstCost (A : QAlg) (D : OracleCirc) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | T + 1, h =>
      A.tm.time.eval h.length + (A.step h).cost D +
        match A.step h with
        | .done _ => 0
        | .coin => max (worstCost A D T (h ++ [true])) (worstCost A D T (h ++ [false]))
        | .circ _ k _ _ => Finset.univ.sup (fun o : Fin k → Bool => worstCost A D T (h ++ List.ofFn o))

/-! ## Part 4b. LWE objects (Sections 3, 4; Theorems B, C) -/

open Classical in
/-- Basis state on `M` qubits whose input register `inReg t` (for `t < bits.length`) carries
    `bits.getD t false`; all other qubits are `|0⟩`. Registers are assumed injective. -/
def regBasis {M : ℕ} (inReg : ℕ → Fin M) (bits : List Bool) : Basis M :=
  fun q => decide (∃ t, t < bits.length ∧ inReg t = q ∧ bits.getD t false = true)

/-- Amplitude function of a basis state. -/
def basisState {M : ℕ} (x : Basis M) : Basis M → ℂ := fun y => if y = x then 1 else 0

/-- An LWE oracle (solver or distinguisher, Definition 3.1): a circuit without quantum advice
    (`O.circ` on `O.M` qubits) with input register `inReg` (the bits of an instance, see
    `lweBits`) and output register `outReg` (for a solver: the bits of the secret; for a
    distinguisher: bit `0` is the output bit). -/
structure LWEOracle (ℓq r : ℕ) where
  O : OracleCirc
  inReg : ℕ → Fin O.M
  outReg : ℕ → Fin O.M

/-- Unitary run of an LWE oracle on an input bit string. -/
def oracleRun {ℓq r : ℕ} (W : LWEOracle ℓq r) (inp : List Bool) : Basis W.O.M → ℂ :=
  runCirc id W.O.circ (basisState (regBasis W.inReg inp))

open Classical in
/-- Born probability that the output register reads the bit string `out`. -/
def oracleOutProb {ℓq r : ℕ} (W : LWEOracle ℓq r) (inp out : List Bool) : ℝ :=
  ∑ x : Basis W.O.M, if (∀ t, t < out.length → x (W.outReg t) = out.getD t false)
    then Complex.normSq (oracleRun W inp x) else 0

/-- Acceptance probability of a distinguisher-style oracle on an input (output bit `0`). -/
def oracleAcc {ℓq r : ℕ} (W : LWEOracle ℓq r) (inp : List Bool) : ℝ :=
  ∑ x : Basis W.O.M, if x (W.outReg 0) = true then Complex.normSq (oracleRun W inp x) else 0

/-- Bits of `v` in `w` positions, least significant first. -/
def bitsOfNat (w v : ℕ) : List Bool := (List.range w).map (fun j => v.testBit j)

/-- Truncation of a real `x` (mod 1) to `r` binary digits, as an index in `{0, …, 2ʳ-1}`. -/
def truncIdx (r : ℕ) (x : ℝ) : ℕ := (⌊Int.fract x * (2 : ℝ) ^ r⌋).toNat % 2 ^ r

/-- Encoding of an LWE instance `(a_i, b_i)_{i<m}` (`a : Fin m → Fin k → ℕ` with entries in
    `[0, 2^ℓq)`, `b_i` truncated to `r` bits) as an input bit string: for each sample, the `k`
    entries `a_i j` with `ℓq` bits each, then `b_i` with `r` bits. -/
def lweBits {k m : ℕ} (ℓq r : ℕ) (a : Fin m → Fin k → ℕ) (b : Fin m → ℕ) : List Bool :=
  (List.finRange m).flatMap (fun i =>
    (List.finRange k).flatMap (fun j => bitsOfNat ℓq (a i j)) ++ bitsOfNat r (b i))

/-- Bits of a secret `s ∈ (ℤ_q)ᵏ` (entries in `[0, 2^ℓq)`), `ℓq` bits per entry. -/
def secretBits {k : ℕ} (ℓq : ℕ) (s : Fin k → ℕ) : List Bool :=
  (List.finRange k).flatMap (fun j => bitsOfNat ℓq (s j))

/-- Noisy LWE right-hand sides `b_i = trunc_r(⟨a_i, s⟩/q + e_i)` (Definition 3.1, with the
    truncation to binary digits of Section 3.1). `q` is the modulus. -/
def lweB {k m : ℕ} (q r : ℕ) (a : Fin m → Fin k → ℕ) (s : Fin k → ℕ) (e : Fin m → ℝ) :
    Fin m → ℕ :=
  fun i => truncIdx r ((∑ j, (a i j : ℝ) * (s j : ℝ)) / (q : ℝ) + e i)

/-- Average over LWE instances with uniform secret `s ∈ ℤ_q^k` and uniform `A ∈ ℤ_q^{k×m}`,
    with Gaussian errors `e_i ∼ ν_α` independent (`gaussMeas m α`), of the Born probability
    that a solver's output register reads its secret. Here `q = 2^ℓq`. -/
def solverSuccess (k m ℓq r : ℕ) (W : LWEOracle ℓq r) (α : ℝ) : ℝ :=
  (1 / ((2 ^ ℓq : ℕ) : ℝ) ^ (k + k * m)) *
    ∑ s : Fin k → Fin (2 ^ ℓq), ∑ a : Fin m → Fin k → Fin (2 ^ ℓq),
      ∫ e, oracleOutProb W
            (lweBits ℓq r (fun i j => (a i j : ℕ)) (lweB (2 ^ ℓq) r (fun i j => (a i j : ℕ))
              (fun j => (s j : ℕ)) e))
            (secretBits ℓq (fun j => (s j : ℕ))) ∂(gaussMeas m α)

/-- Average acceptance probability of a distinguisher on LWE instances with uniform secret. -/
def lweAcceptAvg (k m ℓq r : ℕ) (W : LWEOracle ℓq r) (α : ℝ) : ℝ :=
  (1 / ((2 ^ ℓq : ℕ) : ℝ) ^ (k + k * m)) *
    ∑ s : Fin k → Fin (2 ^ ℓq), ∑ a : Fin m → Fin k → Fin (2 ^ ℓq),
      ∫ e, oracleAcc W (lweBits ℓq r (fun i j => (a i j : ℕ))
            (lweB (2 ^ ℓq) r (fun i j => (a i j : ℕ)) (fun j => (s j : ℕ)) e)) ∂(gaussMeas m α)

/-- Average acceptance probability on `m` uniform samples: uniform `a_i ∈ ℤ_q^k` and uniform
    `b_i` on the `2ʳ`-grid, independent. -/
def uniformAcceptAvg (k m ℓq r : ℕ) (W : LWEOracle ℓq r) : ℝ :=
  (1 / ((2 ^ ℓq : ℕ) : ℝ) ^ (k * m)) * (1 / ((2 ^ r : ℕ) : ℝ) ^ m) *
    ∑ a : Fin m → Fin k → Fin (2 ^ ℓq), ∑ b : Fin m → Fin (2 ^ r),
      oracleAcc W (lweBits ℓq r (fun i j => (a i j : ℕ)) (fun i => (b i : ℕ)))

/-- Advantage of a distinguisher for `LWE_{k,m,q,α}` (Definition 3.1(b)). -/
def lweAdvantage (k m ℓq r : ℕ) (W : LWEOracle ℓq r) (α : ℝ) : ℝ :=
  |lweAcceptAvg k m ℓq r W α - uniformAcceptAvg k m ℓq r W|

/-- Worst-case number of coherent calls to `D°` over all branches with fuel `T`
    (all circuits generated on a branch, counted with their calls). -/
def worstCalls (A : QAlg) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | T + 1, h =>
      match A.step h with
      | .done _ => 0
      | .coin => max (worstCalls A T (h ++ [true])) (worstCalls A T (h ++ [false]))
      | .circ _ k _ items => numCalls items +
          Finset.univ.sup (fun o : Fin k → Bool => worstCalls A T (h ++ List.ofFn o))


/-! ## Part 5. Instances, encodings, output predicates -/

/-- Generic standard encoding: injective, with length polynomial in the size of the instance.
    (Polynomial length keeps the time of reading the input within the claimed bounds.) -/
def StdEnc {X : Type} (size : X → ℕ) (enc : X → List Bool) : Prop :=
  Function.Injective enc ∧ ∃ Q : Polynomial ℕ, ∀ x, (enc x).length ≤ Q.eval (size x)

/-- Input of Theorem A: `(B, τ², δ, p)` (the distinguisher `D` is passed separately). -/
structure InstA where
  n : ℕ
  B : Matrix (Fin n) (Fin n) ℚ
  tau2 : ℚ
  delta : ℚ
  p : ℕ

def InstA.size (x : InstA) : ℕ :=
  x.n + bitLenMat x.B + bitLenRat x.tau2 + bitLenRat x.delta + x.p + 1

/-- Input of Theorem B: `(k, m, ℓq, r, α, δ, B)` plus the solver/distinguisher bit. -/
structure InstB where
  n : ℕ
  k : ℕ
  m : ℕ
  ℓq : ℕ
  r : ℕ
  B : Matrix (Fin n) (Fin n) ℚ
  alpha : ℚ
  delta : ℚ
  isSolver : Bool

def InstB.size (x : InstB) : ℕ :=
  x.n + x.k + x.m + x.ℓq + x.r + bitLenMat x.B + bitLenRat x.alpha + bitLenRat x.delta + 1

/-- Input of Theorem C's classical algorithm: `N, k, q, r`, the matrix `A` (columns `a_i`),
    the truncated `b_i`, and the solutions `z_1, …, z_N` (vectors in `ℤᴺ`). -/
structure InstC where
  N : ℕ
  k : ℕ
  q : ℕ
  r : ℕ
  A : Fin k → Fin N → ℕ
  b : Fin N → ℕ
  z : Fin N → Fin N → ℤ

def InstC.size (x : InstC) : ℕ :=
  x.N + x.k + x.q + x.r + 1 + (∑ j, ∑ i, Nat.size (x.A j i)) +
    (∑ i, Nat.size (x.b i)) + (∑ j, ∑ i, Nat.size (x.z j i).natAbs + 1)

/-- Gates of a circuit (or of a distinguisher) lie in the admissible gate set `G`, with
    duplicate-free qubit lists. -/
def OracleOK (G : Finset GateK) (D : OracleCirc) : Prop :=
  ∀ i ∈ D.circ, match i with
    | .gate g qs => g ∈ G ∧ Function.Injective qs
    | .meas _ => True

/-- Every circuit generated by the algorithm (for every history) uses gates from `G`. -/
def gatesIn (G : Finset GateK) (A : QAlg) : Prop :=
  ∀ h : List Bool, match A.step h with
    | .circ _ _ _ items => ∀ it ∈ items, (match it with
        | .ins (.gate g _) => g ∈ G
        | _ => True)
    | _ => True

/-- The algorithm generates no circuits (classical algorithm). -/
def noCircuits (A : QAlg) : Prop :=
  ∀ h : List Bool, match A.step h with
    | .circ _ _ _ _ => False
    | _ => True

/-- Dist of a distinguisher as an oracle circuit. -/
def Dist.oracle {n p : ℕ} (D : Dist n p) : OracleCirc := ⟨D.M, D.circ⟩

open Classical in
/-- Output predicate for Theorem A: a nonzero dual vector of `L = B ℤⁿ` of norm at most `bound`. -/
def goodA (x : InstA) (bound : ℝ) : Option (List ℚ) → Bool := fun o =>
  decide (∃ v : List ℚ, o = some v ∧ v.length = x.n ∧
    (fun i : Fin x.n => ((v.getD i.val 0 : ℚ) : ℝ)) ∈ dualLat x.B ∧
    (fun i : Fin x.n => ((v.getD i.val 0 : ℚ) : ℝ)) ≠ 0 ∧
    eNorm (fun i : Fin x.n => ((v.getD i.val 0 : ℚ) : ℝ)) ≤ bound)

open Classical in
/-- Output predicate for Theorem B: `n` vectors (flattened, row-major by vector), solving
    SIVP_γ for `B`. -/
def goodSIVP (n : ℕ) (γ : ℝ) (B : Matrix (Fin n) (Fin n) ℚ) : Option (List ℚ) → Bool := fun o =>
  decide (∃ flat : List ℚ, o = some flat ∧ flat.length = n * n ∧
    IsSIVPSolution γ B (fun j i => ((flat.getD (j.val * n + i.val) 0 : ℚ) : ℝ)))

/-- Solution of SIVP_γ for an arbitrary lattice set `L` of rank `n`. -/
def IsSIVPSolutionSet {n : ℕ} (γ : ℝ) (L : Set (Fin n → ℝ)) (v : Fin n → (Fin n → ℝ)) : Prop :=
  (∀ j, v j ∈ L ∧ eNorm (v j) ≤ γ * succMin L n) ∧ LinearIndependent ℝ v

/-- The `q`-ary lattice `Λ⊥(A) = {z ∈ ℤᴺ : A z = 0 mod q}` for `A ∈ ℤ_q^{k×N}` as a real set. -/
def qaryLat (q k N : ℕ) (A : Fin k → Fin N → ℕ) : Set (Fin N → ℝ) :=
  {x | ∃ z : Fin N → ℤ, z ∈ qaryPerp q (fun j i => ((A j i : ℕ) : ℤ)) ∧ x = fun i => (z i : ℝ)}

/-- The output distribution weight of `goodProb` used for classical success: `QAlg` with no
    oracle, fuel `T`, output equal to the secret `s` (as a list of `k` entries). -/
def goodSecret (k : ℕ) (s : Fin k → ℕ) : Option (List ℚ) → Bool := fun o =>
  decide (o = some (List.ofFn fun j => ((s j : ℕ) : ℚ)))

/-- Probability that the classical algorithm of Theorem C outputs the secret `s`, over
    `A` uniform in `ℤ_q^{k×N}`, errors `e ∼ ν_α^N`, and `z ∼ zlaw A` (conditionally independent
    of `e` given `A` by construction: the two are sampled from a product). The instance
    encoded is `(A, b = lweB(A, s, e), z)`. Fuel `T`. -/
def recoverProb (A : QAlg) (encC : InstC → List Bool) (N k q r : ℕ) (α : ℝ)
    (zlaw : (Fin k → Fin N → ℕ) → PMF (Fin N → Fin N → ℤ)) (s : Fin k → ℕ) (T : ℕ) : ℝ :=
  (1 / ((q : ℝ)) ^ (k * N)) * ∑ Amat : Fin k → Fin N → Fin q,
    ∫ e, (∑' z : Fin N → Fin N → ℤ,
        ((zlaw (fun j i => (Amat j i : ℕ))) z).toReal *
          goodProb A ({ M := 0, circ := [] } : OracleCirc) (goodSecret k s) T
            (encC { N := N, k := k, q := q, r := r,
                    A := fun j i => (Amat j i : ℕ),
                    b := lweB q r (fun i j => (Amat j i : ℕ)) s e,
                    z := z }))
      ∂(gaussMeas N α)

/-! ## Part 6. The claims -/

/-- Theorem A (short dual vectors from a distinguisher). -/
theorem reading_thm_A :
    ∃ C : ℝ, 0 < C ∧ ∀ encA : InstA → List Bool, StdEnc InstA.size encA →
      ∀ G : AdmissibleGates, ∃ A : QAlg, gatesIn G.G A ∧
        ∃ P : Polynomial ℕ, ∀ (x : InstA) (D : Dist x.n x.p),
          1 ≤ x.p → x.B.det ≠ 0 → 0 < x.tau2 → 0 < x.delta → x.delta ≤ 1 →
          OracleOK G.G D.oracle →
          ∃ T : ℕ, halts A T (encA x) ∧
            (worstCalls A T (encA x) : ℝ) ≤
              C * (x.n : ℝ) ^ 7 * (1 / (x.delta : ℝ)) * (log2 (2 * (x.n : ℝ) / (x.delta : ℝ))) ^ 3 ∧
            (worstCost A D.oracle T (encA x) : ℝ) ≤
              (1 / (x.delta : ℝ)) * (D.oracle.size : ℝ) *
                ((P.eval (x.n + x.p + bitLenMat x.B + bitLenRat x.tau2 + bitLenRat x.delta) : ℕ) : ℝ) ∧
            ((x.delta : ℝ) ≤ advantage x.B x.tau2 D →
              (1 / 2 : ℝ) ≤ goodProb A D.oracle
                (goodA x (C * Real.sqrt (x.n : ℝ) * log2 (2 * (x.n : ℝ) / (x.delta : ℝ)) /
                  Real.sqrt (x.tau2 : ℝ))) T (encA x)) := by
  sorry

/-- Theorem B (quantum reduction from approximate SIVP to LWE), for solvers and distinguishers. -/
theorem reading_thm_B :
    ∀ ξ : ℝ, 1 ≤ ξ → ξ < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ encB : InstB → List Bool, StdEnc InstB.size encB →
      ∀ G : AdmissibleGates, ∃ A : QAlg, gatesIn G.G A ∧
        ∃ P : Polynomial ℕ, ∀ (x : InstB) (W : LWEOracle x.ℓq x.r),
          2 ≤ x.n → 0 < (x.alpha : ℝ) → (x.alpha : ℝ) < 1 →
          0 < (x.delta : ℝ) → (x.delta : ℝ) ≤ 1 → OracleOK G.G W.O →
          (C * (x.n : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt
              (ln ((x.n : ℝ) * x.m / (x.delta : ℝ)) * ln (x.n : ℝ))) ≤ (x.alpha : ℝ) * (2 : ℝ) ^ x.ℓq →
          (x.n : ℝ) ≤ ξ * ((x.k * x.ℓq : ℝ) /
              log2 ((C * (x.n : ℝ) ^ ((5 : ℝ) / 2) * Real.sqrt
                (ln ((x.n : ℝ) * x.m / (x.delta : ℝ)) * ln (x.n : ℝ))) / (x.alpha : ℝ))
              - C * Real.sqrt (x.n : ℝ)) →
          ∃ T : ℕ, halts A T (encB x) ∧
            (worstCost A W.O T (encB x) : ℝ) ≤
              ((P.eval (x.n + x.m + x.ℓq + Nat.ceil (1 / (x.delta : ℝ)) + W.O.size +
                bitLenMat x.B + bitLenRat x.alpha + bitLenRat x.delta) : ℕ) : ℝ) ∧
            ((x.delta : ℝ) ≤ solverSuccess x.k x.m x.ℓq x.r W (x.alpha : ℝ) →
              1 - 1 / (2 : ℝ) ^ x.n ≤
                goodProb A W.O (goodSIVP x.n
                  (C * (x.n : ℝ) ^ ((5 : ℝ) / 4) *
                    Real.sqrt (ln ((x.n : ℝ) * x.m / (x.delta : ℝ))) *
                    (x.alpha : ℝ) ^ (-(1 : ℝ) / 2)) x.B) T (encB x)) ∧
            ((x.delta : ℝ) ≤ lweAdvantage x.k x.m x.ℓq x.r W (x.alpha : ℝ) →
              1 - 1 / (2 : ℝ) ^ x.n ≤
                goodProb A W.O (goodSIVP x.n
                  (C * (x.n : ℝ) ^ ((5 : ℝ) / 4) *
                    Real.sqrt (ln ((x.n : ℝ) * x.m / (x.delta : ℝ))) *
                    (x.alpha : ℝ) ^ (-(1 : ℝ) / 2)) x.B) T (encB x)) := by
  sorry

/-- Theorem C (search LWE to approximate SIVP, the solution of SIVP_γ as trapdoor). -/
theorem reading_thm_C :
    ∃ C : ℝ, 0 < C ∧ ∀ encC : InstC → List Bool, StdEnc InstC.size encC →
      ∃ A : QAlg, noCircuits A ∧ ∃ P : Polynomial ℕ, ∀ (N k q r : ℕ) (α γ ε : ℝ)
        (s : Fin k → Fin q) (zlaw : (Fin k → Fin N → ℕ) → PMF (Fin N → Fin N → ℤ)),
          C ≤ (N : ℝ) → 1 ≤ k → 4 * k ≤ 3 * N → 2 ≤ q →
          C * Real.sqrt (N : ℝ) ≤ (q : ℝ) ^ ((k : ℝ) / (N : ℝ)) →
          log2 (q : ℝ) ≤ (2 : ℝ) ^ N → 0 < α → 1 ≤ γ → 0 < ε → ε < 1 →
          C * γ * Real.sqrt ((N : ℝ) * ln ((N : ℝ) / ε)) * (q : ℝ) ^ ((k : ℝ) / (N : ℝ)) ≤ 1 / α →
          log2 (C * (N : ℝ) / α) ≤ (r : ℝ) →
          (∀ Amat : Fin k → Fin N → ℕ, ∀ z ∈ (zlaw Amat).support,
              IsSIVPSolutionSet γ (qaryLat q k N Amat) (fun j i => (z j i : ℝ))) →
          ∃ T : ℕ, (∀ x : InstC, halts A T (encC x)) ∧
            1 - (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) ≤
              recoverProb A encC N k q r α zlaw (fun j => (s j : ℕ)) T := by
  sorry


/-!
## Comment block: ambiguities, choices, and what each choice changes

Lattices and problems. `L = B ℤⁿ` with `B` rational (`latticeOf`); the dual `L*` is
`{w | ⟨w,x⟩ ∈ ℤ ∀x ∈ L}`. Norms are Euclidean (`eNorm`). `succMin` is `λ_n` as an infimum
over radii; it is only used for lattices of full rank, where it is attained. `SIVP_γ`: an
instance is a nonsingular rational basis (`SIVPInstance`, not used by the claims directly);
a solution is `n` linearly independent vectors of `L` of norm ≤ `γ λ_n` (`IsSIVPSolution`,
`IsSIVPSolutionSet` for an arbitrary set). "Solves with probability ≥ p" is read as: for every
instance `B` (quantifier outside the probability), `goodProb ≥ p`, the probability being over
the algorithm's coins and the oracle's measurement outcomes. Changing this to "on average over
instances" would make the claims weaker.

Gaussians and distinguishers. `ν_s` has density proportional to `exp(-π‖x‖²/s²)` on `ℝⁿ`
(`gaussMeas`); the distribution modulo `L` is represented by coordinates `B⁻¹ z` mod 1
(`gridOf`, `roundGrid`: round to nearest multiple of `2^-p`, ties upward; `Int.fract` reduces
mod 1). A distinguisher with `p` bits is `Dist n p`: a circuit on `M` qubits, an input register
of `n·p` qubits, and an output qubit. Its advantage (`advantage`) is the difference between the
expected acceptance at `z ∼ ν_τ` and the average over the uniform grid, with `τ = √τ²`.

Gate set and circuits (Section 2.1). `AdmissibleGates G`: a finite set of exact complex
unitary matrices containing H, NOT, CNOT, Toffoli, closed under conjugate transpose (inverse),
and universal (for every `N ≥ 2` and unitary `U`, every `ε > 0`, some gate word from `G`
approximates `e^{iθ}U` entrywise within `ε`). Gates are exact: the paper's "entries computable
to precision 2^-j in poly(j) time" is not modelled. This is harmless for a finite gate set
(the entries are finitely many constants), but it is a modelling choice. Universality is an
assumption on `G`, not on the algorithm: a non-universal `G` would make claims about the
algorithm easier or harder for unintended reasons, so it is imposed. States are amplitude
functions on `N`-qubit basis states; `D°` is the list of its gates (measurements dropped); the
output distribution of `D` is the Born distribution of its output qubit(s) after `D°`
(`acc`, `oracleOutProb`), as the paper states for the joint distribution of measurements.

Coherent calls and running time. An algorithm (`QAlg`) is a step function on histories
(encoded input parameters, then coins and measured outcome bits). Each step is computed by a
Mathlib `Turing.TM2ComputableInPolyTime` machine: this is the uniformity requirement. Without
it the claims become trivial (a non-uniform family can hard-code a dual vector for each
input; this is the main reason for the machine). Each step's classical cost is the machine's
polynomial time bound at the history length (`tm.time.eval`). An action is `done`, `coin`, or
`circ N k outs items`; items are plain instructions or `call inv qs`, which applies `D°` (or its
inverse) coherently to the qubit list `qs`. The algorithm never reads `D`'s gates, so it
depends on `D` only through the calls (the paper's definition of "coherent calls"). A call costs
`size(D) = M + #gates`; a qubit costs one step; a coin costs one. `worstCalls` and `worstCost`
take the maximum over all branches, including zero-probability ones ("in all", and Fact 2.2's
"for all sequences of outcomes"). Output writing is not charged (a declared simplification).
Probabilities: `goodProb` is the exact success probability of a fuel-`T` tree; coins are fair,
outcomes have Born probabilities. Halting within `T` on all branches is part of every running-
time claim, so the fuel recursions are exact there. Without the halting conjunct the bounds
would be lower bounds only, making them easier.

Known gap (declared). The TM computes `eb ∘ step`; `eb` is injective, but the decoding of TM
output bits back to an `Action` is not itself required to be polynomial-time. A non-computable
decoder could hide computation in the step function. Closing this needs a second machine for
the decoder, which was not formalized. This makes the time claims slightly weaker than
the paper's model: the time bound is charged only for the TM part.

Input encoding. `StdEnc size enc`: injective, with length polynomial in the size of the
instance. For Theorem A the size is `n + bits(B) + bits(τ²) + bits(δ) + p`; the distinguisher
`D` is not encoded: the algorithm never reads it (it only sees `D` through calls), so the
claimed time is not charged for reading `D` beyond the size factor `size(D)` per call. For
Theorem C the instance includes the solution vectors `z`. `encA`/`encB`/`encC` are
quantified universally before the algorithm, so one algorithm handles all encodings in the
class; an algorithm built for a specific encoding is therefore covered only when it works for
every such encoding. The paper does not fix an encoding; this is the reading.

Theorem A. Quantifier order: `∃ C` (absolute, outermost), then encoding, then gate set `G`,
then `∃ A` (one algorithm for all instances), then `∃ P` (polynomial, chosen after the
algorithm and before the instance), then all instances and distinguishers. `δ⁻¹ · size(D) ·
P(…)` is the printed time bound (linear in `size(D)`, polynomial in `n, p`, and the bit length
of `(B, τ², δ)`). The calls bound `C n⁷ δ⁻¹ log₂³(2n/δ)` holds for every `D` regardless of
advantage (as printed); the probability `≥ 1/2` is conditional on `δ ≤ advantage`. The norm
bound uses `log₂` (as printed) and `τ = √τ²`. Junk: `Real.logb 2 0 = 0` and `Real.sqrt` of a
negative value are never reached (`2n/δ > 0`, `τ² > 0`), so they cannot make the claim easier.

Theorem B. Quantifier order: `∀ ξ ∈ [1,2)`, then `∃ C` (depends on `ξ` only), then the
encoding, then `G`, then `∃ A` (uniform over `n, m, k, ℓq, r, α, δ, B` and the oracle), then
`∃ P`. The hypotheses `αq ≥ Q` and `n ≤ ξ(kℓq/log(Q/α) − C√n)` are as printed, with
`ℓ_δ = ln(nm/δ)`, `Q = C n^{5/2} √(ℓ_δ ln n)`, `q = 2^{ℓq}`, and `ln` for `ℓ_δ` (the paper
writes `ln` there and `log = log₂` elsewhere). `log(Q/α)` is well defined since `Q > 0`
(`n ≥ 2`) and `α ∈ (0,1)`. The approximation factor is `γ = C n^{5/4} √ℓ_δ α^{-1/2}` (as
printed). The success probability `1 − 2^{-n}` is for every SIVP instance `B` and every oracle
satisfying the δ-hypothesis, with the averages of `solverSuccess` (uniform secret, uniform
`A`, Gaussian errors) and of `lweAdvantage` (uniform secret vs uniform grid samples). The
oracle's input is `lweBits`: `ℓq` bits per entry, `r` bits of `b_i` (the number of digits `r`
belongs to the oracle, as printed). Registers are assumed injective (`regBasis` is total, so a
non-injective register is not rejected but gives the wrong circuit input; this is a reading
choice, not a claim-relevant junk). Running time `P(n + m + ℓq + ⌈1/δ⌉ + size(W) + bits(B) +
bits(α) + bits(δ))`: polynomial in `1/δ` (through `⌈1/δ⌉`) and linear-or-better in the circuit
size, as the paper's "fixed ξ" requires. The solver and distinguisher conjuncts share one
algorithm; the `isSolver` bit is part of the input but the claim does not condition on it,
which is the stronger reading.

Theorem C. Quantifier order: `∃ C` (absolute), then encoding, then `∃ A` (a classical
algorithm, `noCircuits`), then `∃ T` for halting on all inputs, then all `N, k, q, r, α, γ, ε`
and the arbitrary secret `s`, then the law of `z`. The hypotheses are as printed: `N ≥ C`,
`1 ≤ k ≤ 3N/4`, `q^{k/N} ≥ C√N`, `log q ≤ 2^N`, `1/α ≥ Cγ√(N ln(N/ε)) q^{k/N}`, `γ ≥ 1`,
`ε ∈ (0,1)`, and `r ≥ log(CN/α)` ("at least" binary digits). The sample `b_i` is the truncation
of `⟨a_i, s⟩/q + e_i` to `r` digits (`lweB`). The hypothesis "z is a solution of SIVP_γ for
Λ⊥(A)" is the support condition on `zlaw A`. "Conditionally independent of the errors given `A`"
is built into `recoverProb`: `z` and `e` are sampled from a product given `A`, so the claim is
about this product model. (This is the only reading in which the conditional independence is
a hypothesis; a dependent coupling would be a different claim.) The conclusion is
`1 − (ε + 2^{-N/8}) ≤ Pr[alg outputs s]`, with the probability over `A` uniform, `e ∼ ν_α^N`,
and `z`; the secret is fixed and arbitrary, as printed.

Junk values, summary: `log₂ 0 = 0`, `ln 0 = 0`, `Real.sqrt` of a negative number `= 0`, `ℕ`
subtraction (not used in claims), division by zero (`1/δ`, `1/α`, `1/τ` only with `δ, α, τ > 0`
in hypotheses). None arises in a way that makes a claim easier: each is guarded by a hypothesis
or is outside the range where the printed formula applies.
-/

end

end ReaderLat3C
