import Mathlib

/-!
# Reader A: parity is not in QAC0 (O149)

Two papers, kept in separate namespaces with separate gate sets and size bounds:
* `ReaderA.Localization` reads `localization.tex`;
* `ReaderA.Trajectories` reads `trajectories.tex`.

Common model. For a finite type `Q` of qubits, `(ℂ²)^{⊗Q}` is the space of functions
`(Q → Bool) → ℂ`: the computational basis is indexed by bit assignments `Q → Bool`, so the tensor
factors are labelled by `Q` and no ordering of qubits is needed. Operators are matrices indexed by
`Q → Bool`. A one-qubit operator `u` on qubit `q` acts as `u ⊗ I` on the other qubits, i.e. the
product operator with factor `u` at `q` and identity elsewhere.
-/

open Matrix Finset

namespace ReaderA

section Common

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Operators on `(ℂ²)^{⊗Q}`. -/
abbrev Op (Q : Type) [Fintype Q] [DecidableEq Q] := Matrix (Q → Bool) (Q → Bool) ℂ

/-- `PARITY(x) = x_1 ⊕ ⋯ ⊕ x_n`. -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool := (List.ofFn x).foldr xor false

/-- Tensor product `⊗_q A_q` of one-qubit operators:
`⟨x| ⊗_q A_q |y⟩ = ∏_q A_q (x_q, y_q)`. -/
def prodOp (A : Q → Matrix Bool Bool ℂ) : Op Q :=
  Matrix.of fun x y => ∏ q, A q (x q) (y q)

/-- The one-qubit operator `u` acting on qubit `q` (identity on the other qubits). -/
def onQubit (q : Q) (u : Matrix Bool Bool ℂ) : Op Q :=
  prodOp (fun k => if k = q then u else 1)

/-- Toffoli action on basis states: flip the target bit iff all control bits are `1`
(with zero controls the condition is empty and the target is always flipped). -/
def toffoliFlip (controls : Finset Q) (target : Q) (y : Q → Bool) : Q → Bool :=
  Function.update y target (xor (y target) (decide (∀ c ∈ controls, y c = true)))

/-- The Toffoli gate as the permutation matrix `|y⟩ ↦ |toffoliFlip y⟩`. -/
def toffoliOp (controls : Finset Q) (target : Q) : Op Q :=
  Matrix.of fun x y => if x = toffoliFlip controls target y then 1 else 0

/-- The computational basis vector `|z₀⟩`. -/
def basisVec (z₀ : Q → Bool) : (Q → Bool) → ℂ := fun z => if z = z₀ then 1 else 0

/-- Born-rule probability that measuring qubit `out` of `U|z₀⟩` in the computational basis gives
`b`, whatever the other qubits hold. -/
noncomputable def outputProb (U : Op Q) (z₀ : Q → Bool) (out : Q) (b : Bool) : ℝ :=
  ∑ z ∈ (univ : Finset (Q → Bool)).filter (fun z => z out = b),
    Complex.normSq ((U *ᵥ basisVec z₀) z)

/-- Start state labels `|x⟩ ⊗ |0⟩^{⊗a}` on `n` input qubits and `a` ancillas. -/
def inputState {n a : ℕ} (x : Fin n → Bool) : Fin n ⊕ Fin a → Bool :=
  Sum.elim x (fun _ => false)

end Common

/-! ## Paper 1: `localization.tex` -/

namespace Localization

/-- Gates: an arbitrary one-qubit unitary, or a Toffoli gate with any finite set of controls
(zero allowed) and one target. -/
inductive Gate (Q : Type) where
  | oneQubit (q : Q) (u : Matrix Bool Bool ℂ)
  | toffoli (controls : Finset Q) (target : Q)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def Gate.support : Gate Q → Finset Q
  | .oneQubit q _ => {q}
  | .toffoli controls target => insert target controls

def Gate.Valid : Gate Q → Prop
  | .oneQubit _ u => u ∈ Matrix.unitaryGroup Bool ℂ
  | .toffoli controls target => target ∉ controls

def Gate.op : Gate Q → Op Q
  | .oneQubit q u => onQubit q u
  | .toffoli controls target => toffoliOp controls target

/-- A parallel layer: valid gates with pairwise disjoint supports. -/
def LayerValid (l : List (Gate Q)) : Prop :=
  (∀ g ∈ l, g.Valid) ∧ l.Pairwise (fun g h => Disjoint g.support h.support)

/-- A layer acts as the product of its gates (they commute, having disjoint supports). -/
def layerOp (l : List (Gate Q)) : Op Q := (l.map Gate.op).prod

/-- A circuit of depth at most `d`: at most `d` valid layers (first layer first in the list). -/
def CircuitValid (d : ℕ) (layers : List (List (Gate Q))) : Prop :=
  layers.length ≤ d ∧ ∀ l ∈ layers, LayerValid l

/-- The circuit unitary `U = layer_k ⋯ layer_1` (first layer applied first). -/
def circuitOp (layers : List (List (Gate Q))) : Op Q := ((layers.map layerOp).reverse).prod

/-- Probability that the measured output qubit equals `PARITY(x)`, starting from
`|x⟩ ⊗ |0⟩^{⊗a}`. -/
noncomputable def successProb {n a : ℕ} (layers : List (List (Gate (Fin n ⊕ Fin a))))
    (out : Fin n ⊕ Fin a) (x : Fin n → Bool) : ℝ :=
  outputProb (circuitOp layers) (inputState x) out (parity x)

/-- Theorem `thm:parity` of `localization.tex`. Total qubits `N = n + a ≤ n^c`. -/
theorem reading_localization_parity (d : ℕ) (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ layers : List (List (Gate (Fin n ⊕ Fin a))), CircuitValid d layers →
      ∀ out : Fin n ⊕ Fin a,
        ∃ x : Fin n → Bool, successProb layers out x < 1 / 2 + ε := sorry

/-- The sentence after `thm:parity`: `ε = 1/6`, success threshold `2/3`. -/
theorem reading_localization_parity_twoThirds (d : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ layers : List (List (Gate (Fin n ⊕ Fin a))), CircuitValid d layers →
      ∀ out : Fin n ⊕ Fin a,
        ∃ x : Fin n → Bool, successProb layers out x < 2 / 3 := sorry

/-! ### Counts, product projections and the class `𝒰_d(N)` -/

/-- `|v⟩⟨v|` on one qubit. -/
def rankOne (v : Bool → ℂ) : Matrix Bool Bool ℂ := Matrix.of fun a b => v a * star (v b)

/-- A unit vector of `ℂ²`. -/
def IsUnit2 (v : Bool → ℂ) : Prop := ∑ b, Complex.normSq (v b) = 1

/-- A count `M = Σ_{i ∈ S} (I - |v_i⟩⟨v_i|)_i` with unit reference vectors. -/
structure Count (N : ℕ) where
  S : Finset (Fin N)
  v : Fin N → Bool → ℂ
  unit : ∀ i ∈ S, IsUnit2 (v i)

/-- The operator `M`. -/
def Count.op {N : ℕ} (M : Count N) : Op (Fin N) :=
  ∑ i ∈ M.S, onQubit i (1 - rankOne (M.v i))

/-- Joint eigenprojection of the commuting summands for `T ⊆ S`:
`⊗_{i ∈ T} (I - |v_i⟩⟨v_i|) ⊗_{i ∈ S \ T} |v_i⟩⟨v_i| ⊗ I`, on which `M = |T|`. -/
def Count.sector {N : ℕ} (M : Count N) (T : Finset (Fin N)) : Op (Fin N) :=
  prodOp fun q => if q ∈ T then 1 - rankOne (M.v q) else if q ∈ M.S then rankOne (M.v q) else 1

/-- Spectral projection `[M ≥ r] = Σ_{T ⊆ S, |T| ≥ r} sector T`. -/
noncomputable def Count.geProj {N : ℕ} (M : Count N) (r : ℝ) : Op (Fin N) :=
  ∑ T ∈ M.S.powerset.filter (fun T => r ≤ (T.card : ℝ)), M.sector T

/-- Spectral projection `[M = 0] = ⊗_{i ∈ S} |v_i⟩⟨v_i|`, a product projection. -/
def Count.zeroProj {N : ℕ} (M : Count N) : Op (Fin N) := M.sector ∅

/-- A product-state reflection gate `I - 2A`, `A = ⊗_{q ∈ G} |w_q⟩⟨w_q|` on its (nonempty) set
of qubits `G`, identity elsewhere. -/
structure ReflGate (N : ℕ) where
  G : Finset (Fin N)
  w : Fin N → Bool → ℂ
  nonempty : G.Nonempty
  unit : ∀ q ∈ G, IsUnit2 (w q)

def ReflGate.op {N : ℕ} (g : ReflGate N) : Op (Fin N) :=
  1 - (2 : ℂ) • prodOp (fun q => if q ∈ g.G then rankOne (g.w q) else 1)

/-- `R` is a layer of reflection gates with pairwise disjoint supports (empty layer = `I`). -/
def IsReflLayer {N : ℕ} (R : Op (Fin N)) : Prop :=
  ∃ gs : List (ReflGate N), gs.Pairwise (fun g h => Disjoint g.G h.G) ∧
    R = (gs.map ReflGate.op).prod

/-- `L` is a product of one-qubit unitaries (one per qubit; identities allowed). -/
def IsLocalLayer {N : ℕ} (L : Op (Fin N)) : Prop :=
  ∃ u : Fin N → Matrix Bool Bool ℂ, (∀ q, u q ∈ Matrix.unitaryGroup Bool ℂ) ∧ L = prodOp u

/-- `(L_j R_j) ⋯ (L_1 R_1) L_0`. -/
def normalForm {N : ℕ} (L R : ℕ → Op (Fin N)) : ℕ → Op (Fin N)
  | 0 => L 0
  | j + 1 => L (j + 1) * R (j + 1) * normalForm L R j

/-- The class `𝒰_d(N)`. -/
def classU (d N : ℕ) : Set (Op (Fin N)) :=
  {U | ∃ L R : ℕ → Op (Fin N), (∀ j, IsLocalLayer (L j)) ∧ (∀ j, IsReflLayer (R j)) ∧
    U = normalForm L R d}

open scoped Matrix.Norms.L2Operator in
/-- Theorem `thm:localization`, with `‖·‖` the L2 operator norm on `(ℂ²)^{⊗N}`. -/
theorem reading_localization (d : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ U ∈ classU d N, ∀ M D : Count N,
      ‖M.geProj ((N : ℝ) ^ t) * U * D.zeroProj * Uᴴ * M.zeroProj‖ ≤
        Real.exp (-((N : ℝ) ^ s)) := sorry

end Localization

/-! ## Paper 2: `trajectories.tex` -/

namespace Trajectories

/-- Gates: an arbitrary one-qubit unitary, or a generalized Toffoli gate with `t ≥ 1` distinct
controls and a distinct target. -/
inductive Gate (Q : Type) where
  | oneQubit (q : Q) (u : Matrix Bool Bool ℂ)
  | toffoli (controls : Finset Q) (target : Q)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def Gate.support : Gate Q → Finset Q
  | .oneQubit q _ => {q}
  | .toffoli controls target => insert target controls

def Gate.Valid : Gate Q → Prop
  | .oneQubit _ u => u ∈ Matrix.unitaryGroup Bool ℂ
  | .toffoli controls target => controls.Nonempty ∧ target ∉ controls

def Gate.op : Gate Q → Op Q
  | .oneQubit q u => onQubit q u
  | .toffoli controls target => toffoliOp controls target

def LayerValid (l : List (Gate Q)) : Prop :=
  (∀ g ∈ l, g.Valid) ∧ l.Pairwise (fun g h => Disjoint g.support h.support)

def layerOp (l : List (Gate Q)) : Op Q := (l.map Gate.op).prod

/-- At most `d` layers of gates with pairwise disjoint supports. -/
def CircuitValid (d : ℕ) (layers : List (List (Gate Q))) : Prop :=
  layers.length ≤ d ∧ ∀ l ∈ layers, LayerValid l

def circuitOp (layers : List (List (Gate Q))) : Op Q := ((layers.map layerOp).reverse).prod

/-- Probability that the answer (measured qubit `out`, possibly an input qubit) equals
`PARITY_n(x)`, starting from `|x⟩|0⟩^{⊗a}`. -/
noncomputable def successProb {n a : ℕ} (layers : List (List (Gate (Fin n ⊕ Fin a))))
    (out : Fin n ⊕ Fin a) (x : Fin n → Bool) : ℝ :=
  outputProb (circuitOp layers) (inputState x) out (parity x)

/-- Theorem `thm:parity` of `trajectories.tex`. Total qubits `n + a ≤ C (n+1)^k`. -/
theorem reading_trajectories_parity (d k C : ℕ) (hd : 0 < d) (hk : 0 < k) (hC : 0 < C)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, n + a ≤ C * (n + 1) ^ k →
      ∀ layers : List (List (Gate (Fin n ⊕ Fin a))), CircuitValid d layers →
      ∀ out : Fin n ⊕ Fin a,
        ∃ x : Fin n → Bool, successProb layers out x < 1 / 2 + ε := sorry

/-- The specialization `ε = 1/6`: success probability strictly below `2/3` on some input. -/
theorem reading_trajectories_parity_twoThirds (d k C : ℕ) (hd : 0 < d) (hk : 0 < k)
    (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, n + a ≤ C * (n + 1) ^ k →
      ∀ layers : List (List (Gate (Fin n ⊕ Fin a))), CircuitValid d layers →
      ∀ out : Fin n ⊕ Fin a,
        ∃ x : Fin n → Bool, successProb layers out x < 2 / 3 := sorry

end Trajectories

end ReaderA

/-
Ambiguities and choices (reader A).

Common.
* Hilbert space and qubit order: `(ℂ²)^{⊗Q}` is `(Q → Bool) → ℂ`, operators are
  `Matrix (Q → Bool) (Q → Bool) ℂ`. Tensor factors are labelled by the qubit type `Q`, so there is
  no linear order to choose; a tensor product of one-qubit operators is `prodOp`
  (`⟨x|⊗A_q|y⟩ = ∏_q A_q(x_q,y_q)`). A one-qubit gate `u` on qubit `q` is `prodOp` with `u` at `q`
  and `1` elsewhere. A Toffoli gate is the permutation matrix of `y ↦ y` with the target bit XORed
  with the AND of the control bits.
* Qubits for the parity theorems: `Fin n ⊕ Fin a` (n inputs plus `a` ancillas), `N = n + a`, so
  no ℕ subtraction; the start state is `|x⟩ ⊗ |0⟩^{⊗a}` = basis vector `Sum.elim x (fun _ => 0)`.
* Layers: lists of gates with pairwise disjoint supports; a layer acts as the product of its
  gates' matrices (order irrelevant since they commute). A circuit of depth at most `d` is a list
  of at most `d` layers, applied first to last: `U = layer_k ⋯ layer_1`.
* Measurement: success probability is the Born probability `Σ_{z : z_out = PARITY(x)} |⟨z|U|x,0⟩|²`
  that the designated output qubit reads `PARITY(x)`, summing over everything the other qubits
  hold (input need not be preserved, garbage unrestricted). The output qubit is any qubit
  (an input or an ancilla) in both papers.
* "No circuit computes PARITY with probability ≥ 1/2+ε for every x" is stated as: for every valid
  circuit and output qubit there is an input `x` with success probability `< 1/2 + ε`. The circuit
  is quantified after `n` (and `a`), the bad input after the circuit; `n₀` depends only on the
  theorem's constants. Gates may depend on `n` but not on `x` (they are fixed before `x`).
* Unitarity of one-qubit gates: `u ∈ Matrix.unitaryGroup Bool ℂ`.

localization.tex.
* Toffoli gates: any finite set of controls, target not among them; zero controls allowed (this is
  the one-qubit `X` gate, already a one-qubit unitary, so it changes nothing).
* Size: `((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c` (`Real.rpow` with base the cast of `n ≥ 0`), `c ≥ 1`
  real, `d : ℕ` (nonnegative integer, `d = 0` allowed), `0 < ε ≤ 1/2`. The `ε = 1/6` sentence is
  the separate theorem with threshold `2/3`.
* Operator norm: Mathlib's L2 operator norm on matrices (`open scoped Matrix.Norms.L2Operator`),
  i.e. the operator norm on `(ℂ²)^{⊗N}` with its Euclidean norm.
* Counts: `S : Finset (Fin N)`, reference vectors `v_i` unit in `ℂ²` (only `i ∈ S` constrained).
  Spectral projections are defined combinatorially: the summands `P_i = (I - |v_i⟩⟨v_i|)_i`
  commute; for `T ⊆ S` the sector `Π_T = ∏_{i∈T} P_i ∏_{i∈S\T}(I - P_i)` (a product operator) is
  the joint eigenprojection on which `M = |T|`, the `Π_T` are orthogonal and sum to `I`. Hence
  `[M ≥ r] = Σ_{T ⊆ S, |T| ≥ r} Π_T` (comparison `r ≤ |T|` in `ℝ`) and `[M = 0] = Π_∅
  = ⊗_{i∈S} |v_i⟩⟨v_i|`. `Count.op` (the operator `M` itself) is defined for reference.
* Product projections appear as `[D = 0]` for a count `D` (the text says these are exactly the
  product projections); so "every pair of counts `M, D`" covers every product projection.
* `𝒰_d(N)`: `U = (L_d R_d) ⋯ (L_1 R_1) L_0` via `normalForm`, with every `L_j` a tensor product
  of one-qubit unitaries over all qubits (identity factors allowed) and every `R_j` a product of
  reflection gates `I - 2A` with pairwise disjoint nonempty supports, `A` the tensor product of
  rank-one projections `|w_q⟩⟨w_q|` on the gate's qubits (empty list = identity layer). The
  families `L, R` are indexed by `ℕ` and constrained for all indices; only `L_0..L_d`,
  `R_1..R_d` enter (`R 0` is unused).
* `thm:localization`: `d : ℕ`, reals `0 ≤ s < t`, `N^t` and `N^s` as `Real.rpow` of the cast
  `(N : ℝ) ≥ 0`, bound `Real.exp (-(N^s))`; `∃ N₀` before `∀ N ≥ N₀, ∀ U M D`, so the threshold
  depends only on `d, s, t`.

trajectories.tex.
* Generalized Toffoli gates: nonempty control set (`t ≥ 1`), distinct controls (a `Finset`),
  target not a control. Arbitrary one-qubit unitaries.
* `d, k, C` positive naturals, size `n + a ≤ C (n+1)^k` in `ℕ` (n inputs plus all ancillas).
  Probability strictly less than `1/2 + ε`; the `ε = 1/6` specialization (strictly below `2/3`)
  is a separate theorem.
-/
