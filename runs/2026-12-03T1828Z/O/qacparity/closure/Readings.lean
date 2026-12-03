import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


open scoped Matrix.Norms.L2Operator
open Matrix

namespace ReaderB

noncomputable section

/-- Computational basis of `N` qubits: bit strings `Fin N → Bool` (qubit `j` has bit `y j`). -/
abbrev Idx (N : ℕ) := Fin N → Bool

/-- Operators on `(ℂ²)^{⊗N}`, as matrices in the computational basis (L2 operator norm via
`Matrix.Norms.L2Operator`). -/
abbrev Op (N : ℕ) := Matrix (Idx N) (Idx N) ℂ

/-- A one-qubit operator `U` acting on qubit `q`, identity on all others. -/
def embed1 {N : ℕ} (q : Fin N) (U : Matrix Bool Bool ℂ) : Op N :=
  fun y z => open Classical in if (∀ j, j ≠ q → y j = z j) then U (y q) (z q) else 0

/-- Toffoli gate: flips target `q` iff all qubits in `C` are 1 (a permutation matrix). `C = ∅`
gives a NOT gate. -/
def toffoliMat {N : ℕ} (C : Finset (Fin N)) (q : Fin N) : Op N :=
  fun y z => open Classical in
    if y = (if ∀ c ∈ C, z c = true then Function.update z q (!(z q)) else z) then 1 else 0

/-- Parity of an input string. -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  open Classical in decide (Odd (Finset.univ.filter (fun i => x i = true)).card)

/-- Start state `|x⟩ ⊗ |0⟩^{a}`: qubits `0..n-1` are inputs, then `a` ancillas, all `false`. -/
def startIdx {n a : ℕ} (x : Fin n → Bool) : Idx (n + a) := Fin.append x (fun _ : Fin a => false)

/-- Born probability that measuring qubit `o` of `U |x,0⟩` gives `parity x` (all other registers
summed over). -/
def succProb {n a : ℕ} (U : Op (n + a)) (o : Fin (n + a)) (x : Fin n → Bool) : ℝ :=
  open Classical in
  ∑ y ∈ (Finset.univ : Finset (Idx (n + a))).filter (fun y => y o = parity x),
    Complex.normSq (U y (startIdx x))

/-- Generic parallel layer: product of gate matrices, pairwise disjoint supports. -/
def layerMat {N : ℕ} {G : Type} (mat : G → Op N) (l : List G) : Op N := (l.map mat).prod

def LayerOk {N : ℕ} {G : Type} (supp : G → Finset (Fin N)) (l : List G) : Prop :=
  l.Pairwise (fun g h => Disjoint (supp g) (supp h))

/-- Circuit: list of layers, first layer applied first (so the matrix is `L_k ⋯ L_1`). Depth at
most `d` means at most `d` layers (empty layers allowed). -/
def circMat {N : ℕ} {G : Type} (mat : G → Op N) (ls : List (List G)) : Op N :=
  ((ls.reverse).map (layerMat mat)).prod

/-! ### Paper 1 gate set: one-qubit unitaries and Toffoli with any number of controls -/
namespace P1

inductive Gate (N : ℕ) : Type
  | oneQubit (q : Fin N) (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ)
  | toffoli (C : Finset (Fin N)) (q : Fin N) (hq : q ∉ C)

def Gate.supp {N : ℕ} : Gate N → Finset (Fin N)
  | .oneQubit q _ _ => {q}
  | .toffoli C q _ => insert q C

def Gate.mat {N : ℕ} : Gate N → Op N
  | .oneQubit q U _ => embed1 q U
  | .toffoli C q _ => toffoliMat C q

/-- Theorem thm:parity. `N = n + a` total qubits, `a` ancillas; the bound `N ≤ n^c` is in `ℝ`
with `Real.rpow` of a natural cast. -/
theorem readingParity (d : ℕ) (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ ls : List (List (Gate (n + a))), ls.length ≤ d → (∀ l ∈ ls, LayerOk Gate.supp l) →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        succProb (circMat Gate.mat ls) o x < 1 / 2 + ε := sorry

/-- Success threshold 2/3 (ε = 1/6). -/
theorem readingParityTwoThirds (d : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ ls : List (List (Gate (n + a))), ls.length ≤ d → (∀ l ∈ ls, LayerOk Gate.supp l) →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        succProb (circMat Gate.mat ls) o x < 2 / 3 := sorry

end P1

/-! ### Localization -/

/-- Tensor product of one-qubit operators, one per qubit. -/
def tensorOp {N : ℕ} (m : Fin N → Matrix Bool Bool ℂ) : Op N :=
  fun y z => ∏ q, m q (y q) (z q)

/-- `|v⟩⟨v|` as a one-qubit operator. -/
def ketbra (v : Bool → ℂ) : Matrix Bool Bool ℂ := fun b c => v b * star (v c)

/-- Data of a count `M = Σ_{i∈S} (I - |v_i⟩⟨v_i|)_i` (unit reference vectors on `S`); the same data
also describes a product projection `⊗_{i∈S} |v_i⟩⟨v_i|` (its support is `S`). -/
structure RefData (N : ℕ) where
  S : Finset (Fin N)
  v : Fin N → Bool → ℂ
  unit : ∀ q ∈ S, ∑ b, Complex.normSq (v q b) = 1

/-- Combinatorial spectral projection: the sum over `T ⊆ S` with `P |T|` of the commuting
projections "`I - |v⟩⟨v|` on `T`, `|v⟩⟨v|` on `S \ T`, identity elsewhere". On that joint eigenspace
`M` has eigenvalue `|T|`. -/
def RefData.specProj {N : ℕ} (M : RefData N) (P : ℕ → Prop) : Op N :=
  open Classical in
  ∑ T ∈ M.S.powerset.filter (fun T => P T.card),
    tensorOp (fun q => if q ∈ T then 1 - ketbra (M.v q)
      else if q ∈ M.S then ketbra (M.v q) else 1)

/-- `[M ≥ r]`. -/
def RefData.geProj {N : ℕ} (M : RefData N) (r : ℝ) : Op N := M.specProj (fun k => r ≤ (k : ℝ))

/-- `[M = 0]`: the product projection `⊗_{i∈S} |v_i⟩⟨v_i|`. -/
def RefData.zeroProj {N : ℕ} (M : RefData N) : Op N := M.specProj (fun k => k = 0)

/-- The product projection `A` (as data) as a matrix. -/
def RefData.prodProj {N : ℕ} (A : RefData N) : Op N :=
  open Classical in tensorOp (fun q => if q ∈ A.S then ketbra (A.v q) else 1)

/-- Reflection gate `I - 2A`. -/
def RefData.refl {N : ℕ} (A : RefData N) : Op N := 1 - (2 : ℂ) • A.prodProj

/-- Layer of reflections with disjoint supports. -/
def reflLayer {N : ℕ} (R : List (RefData N)) : Op N := (R.map RefData.refl).prod

/-- The class `𝒰_d(N)`: `U = (L_d R_d) ⋯ (L_1 R_1) L_0`, built recursively as
`(L_{d+1} R_{d+1}) · (previous)`; identity layers allowed (`u q = 1`, `R = []`). -/
inductive InUd (N : ℕ) : ℕ → Op N → Prop
  | zero (u : Fin N → Matrix Bool Bool ℂ) (hu : ∀ q, u q ∈ Matrix.unitaryGroup Bool ℂ) :
      InUd N 0 (tensorOp u)
  | succ {d : ℕ} {U' : Op N} (h : InUd N d U') (u : Fin N → Matrix Bool Bool ℂ)
      (hu : ∀ q, u q ∈ Matrix.unitaryGroup Bool ℂ) (R : List (RefData N))
      (hR : R.Pairwise (fun A B => Disjoint A.S B.S)) :
      InUd N (d + 1) (tensorOp u * reflLayer R * U')

/-- Theorem thm:localization. -/
theorem readingLocalization (d : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ U : Op N, InUd N d U → ∀ M D : RefData N,
      ‖M.geProj ((N : ℝ) ^ t) * U * D.zeroProj * Uᴴ * M.zeroProj‖ ≤ Real.exp (-((N : ℝ) ^ s)) :=
  sorry

/-! ### Paper 2 gate set: Toffoli with at least one control -/
namespace P2

inductive Gate (N : ℕ) : Type
  | oneQubit (q : Fin N) (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ)
  | toffoli (C : Finset (Fin N)) (hC : C.Nonempty) (q : Fin N) (hq : q ∉ C)

def Gate.supp {N : ℕ} : Gate N → Finset (Fin N)
  | .oneQubit q _ _ => {q}
  | .toffoli C _ q _ => insert q C

def Gate.mat {N : ℕ} : Gate N → Op N
  | .oneQubit q U _ => embed1 q U
  | .toffoli C _ q _ => toffoliMat C q

/-- Theorem thm:parity of the trajectories paper: positive integers `d, k, C`; `n₀` depends only on
`d, k, C, ε`; total qubits `n + a ≤ C (n+1)^k` (natural-number arithmetic); the output qubit is
any qubit (possibly an input qubit). -/
theorem readingParity (d k C : ℕ) (hd : 0 < d) (hk : 0 < k) (hC : 0 < C) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, n + a ≤ C * (n + 1) ^ k →
      ∀ ls : List (List (Gate (n + a))), ls.length ≤ d → (∀ l ∈ ls, LayerOk Gate.supp l) →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        succProb (circMat Gate.mat ls) o x < 1 / 2 + ε := sorry

/-- Specialization `ε = 1/6`: success strictly below 2/3. -/
theorem readingParityTwoThirds (d k C : ℕ) (hd : 0 < d) (hk : 0 < k) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ, n + a ≤ C * (n + 1) ^ k →
      ∀ ls : List (List (Gate (n + a))), ls.length ≤ d → (∀ l ∈ ls, LayerOk Gate.supp l) →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        succProb (circMat Gate.mat ls) o x < 2 / 3 := sorry

end P2

end

/-
Ambiguities and choices.
* Hilbert space: matrices over the computational basis `Fin N → Bool`; bit `y j` is qubit `j`. This
  is the tensor-product basis with qubit `j` as the `j`-th factor; a gate on qubit `q` is
  `embed1 q U` (entry `U (y q) (z q)` when `y` and `z` agree off `q`), a Toffoli with controls `C` and
  target `q` is the permutation matrix `|z⟩ ↦ |z with q flipped iff all of C are 1⟩`. Operator norm
  is the L2 operator norm (`Matrix.Norms.L2Operator`).
* Qubits: `N = n + a` total qubits (no ℕ subtraction), inputs are `Fin.castAdd`/first `n`, ancillas
  after; start state `Fin.append x (fun _ => false)`.
* Paper 1 gates: one-qubit unitaries (`unitaryGroup Bool ℂ`) and Toffoli with any finite set of
  controls, including zero controls (a NOT, already a one-qubit unitary, so the class is the same).
  Paper 2 gates: at least one control (`C.Nonempty`); gate sets are separate inductive types.
* Layer: a list of gates with pairwise disjoint supports; its matrix is the product of the gate
  matrices (they commute, so order is irrelevant). Circuit depth at most `d`: a list of at most `d`
  layers (an empty layer is the identity). The first list element acts first.
* Success probability: sum over all basis states `y` whose output-qubit bit `y o = parity x` of
  `|⟨y|U|x,0⟩|²` (Born rule; other registers arbitrary, input not preserved). Output qubit is any
  `o : Fin (n+a)`, including an input qubit. Circuit and `o` quantified after `n`, `a`; bad `x`
  after the circuit (`∃ x, prob < 1/2 + ε`).
* "Sufficiently large `n`": `∃ n₀, ∀ n ≥ n₀`. `n₀` is chosen before the circuit and depends only on
  the fixed parameters (d, c, ε or d, k, C, ε). At `n = 0`, `0^c = 0` for `c ≥ 1`; irrelevant since
  `n₀` may be large.
* Paper 1 size bound: `(n+a : ℝ) ≤ n^c` with `Real.rpow` of a natural cast (base ≥ 0). Paper 2:
  `n + a ≤ C (n+1)^k` in ℕ. d, k, C positive naturals in paper 2; `d ≥ 0` in paper 1.
* ε = 1/6 corollaries state success strictly below 2/3 (`1/2 + 1/6 = 2/3`), as separate theorems.
* Counts, product projections: `RefData` (support `S`, vectors `v`, unit on `S`; unit is
  `Σ |v q b|² = 1`). Count `M` and product projection `A` use the same data. Spectral projections are
  defined combinatorially: `[M ≥ r]` is the sum over `T ⊆ S` with `r ≤ |T|` of
  `⊗ (I - |v⟩⟨v| on T, |v⟩⟨v| on S \ T, I elsewhere)`; `[M = 0]` is the sum over
  `|T| = 0` (only `T = ∅`), which equals the product projection. Since the summands are commuting projections,
  the joint eigenspaces give exactly the spectral decomposition of `M`.
* `𝒰_d(N)`: inductive predicate; `L_j` is a tensor of one-qubit unitaries (identity allowed),
  `R_j` a list of disjoint-support reflections `I - 2A` (support may be empty, then `I - 2A = -I`,
  a global phase; identity layers = empty list). `U = (L_{d+1} R_{d+1}) U'`.
* Localization: exponents `N^t`, `exp(-N^s)` are real powers of a natural cast with `t > s ≥ 0`
  (so `t > 0`); `N₀` depends only on `d, s, t`, chosen before `N, U, M, D`. `U†` is
  `Matrix.conjTranspose`.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


/-!
# Reader C, family `qacparity` (target O149)

Two papers on constant-depth quantum circuits with one-qubit gates and Toffoli
gates, kept apart:

* `ReaderC.QACParity.Localization` (`localization.tex`): product-projection
  localization in the normal form (L_d R_d) ⋯ (L_1 R_1) L_0, and the parity lower
  bound in the "for all sufficiently large n" form.
* `ReaderC.QACParity.Trajectories` (`trajectories.tex`): the generalized Toffoli
  model with at least one control, and the parity theorem with at most
  C (n+1)^k total qubits.

Shared infrastructure (basis states, tensor products, Toffoli matrices, circuit
products, the start state, the output probability, and the L2 operator norm) is
written once in `ReaderC.QACParity` and is independent of the gate set.
-/

open Filter Topology

namespace ReaderC

namespace QACParity

/-! ## Shared infrastructure -/

/-- Computational basis states of N qubits. Qubit k has value x k ∈ Bool. -/
abbrev Basis (N : ℕ) : Type := Fin N → Bool

/-- Operators on (ℂ²)^{⊗N}, as matrices indexed by computational basis states.
The qubit order is the index order Fin N, with qubit k the k-th tensor factor. -/
abbrev Op (N : ℕ) : Type := Matrix (Basis N) (Basis N) ℂ

/-- Tensor product of one-qubit 2×2 matrices f k, one for each qubit k:
the entry at (x, y) is Π_k f k (x k) (y k). -/
def prodMat {N : ℕ} (f : Fin N → Matrix Bool Bool ℂ) : Op N :=
  Matrix.of fun x y => ∏ k, f k (x k) (y k)

/-- A one-qubit matrix u acting on qubit k, identity on the other qubits. -/
def oneQubitOp {N : ℕ} (k : Fin N) (u : Matrix Bool Bool ℂ) : Op N :=
  prodMat (fun j => if j = k then u else 1)

/-- The Toffoli map with control set C and target a (a ∉ C): flip bit a iff every
control bit is 1, and leave the basis state unchanged otherwise. -/
def toffoliMap {N : ℕ} (C : Finset (Fin N)) (a : Fin N) (x : Basis N) : Basis N :=
  if ∀ j ∈ C, x j = true then Function.update x a (!x a) else x

/-- The permutation matrix of the Toffoli map: entry (x, y) is 1 iff y = toffoliMap x. -/
def toffoliOp {N : ℕ} (C : Finset (Fin N)) (a : Fin N) : Op N :=
  Matrix.of fun x y => if y = toffoliMap C a x then 1 else 0

/-- Tensor product on the finite set S of one-qubit matrices f k (k ∈ S), with the
identity on the qubits outside S. The entry is [x = y off S] Π_{k ∈ S} f k (x k) (y k). -/
def tensorOn {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Matrix Bool Bool ℂ) : Op N :=
  Matrix.of fun x y =>
    (if ∀ k ∉ S, x k = y k then (1 : ℂ) else 0) * ∏ k ∈ S, f k (x k) (y k)

/-- The rank-one projection |v⟩⟨v| on one qubit, for v : Bool → ℂ. -/
def rankOne (v : Bool → ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b b' => v b * star (v b')

/-- The operator of a circuit: layers are products of their gates (the gates in a
layer have disjoint supports, so their order does not matter), and the circuit is
the product of its layers in temporal order, the first layer acting first. -/
def circuitOp {G : Type} (N : ℕ) (op : G → Op N) (c : List (List G)) : Op N :=
  ((c.map fun L => (L.map op).prod).reverse).prod

/-- A circuit is valid when the supports of the gates in each layer are pairwise
disjoint. -/
def ValidCircuit {N : ℕ} {G : Type} (supp : G → Finset (Fin N)) (c : List (List G)) : Prop :=
  ∀ L ∈ c, (L.map supp).Pairwise (fun A B => Disjoint A B)

/-- The start state |x⟩ ⊗ |0⟩^{⊗a} on n inputs and a ancillas, with the n inputs
indexed by the first n qubits and the ancillas by the last a qubits. -/
def startVec (n a : ℕ) (x : Fin n → Bool) : Basis (n + a) → ℂ :=
  fun y =>
    if (∀ k : Fin n, y (Fin.castAdd a k) = x k) ∧ (∀ k : Fin a, y (Fin.natAdd n k) = false)
    then 1 else 0

/-- The Born-rule probability that the measured output qubit o of the state ψ
gives the value b; the other registers are summed over. -/
def outProb {N : ℕ} (ψ : Basis N → ℂ) (o : Fin N) (b : Bool) : ℝ :=
  ∑ y : Basis N, if y o = b then Complex.normSq (ψ y) else 0

/-- PARITY(x) = x_1 ⊕ ⋯ ⊕ x_n, as a Bool: true iff the number of ones is odd. -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun k => x k = true).card)

/-- The success probability on x of the operator U (on n inputs and a ancillas)
with output qubit o: the Born-rule probability that the measured output equals
PARITY(x). The input is not required to be preserved. -/
def successOf {n a : ℕ} (U : Op (n + a)) (o : Fin (n + a)) (x : Fin n → Bool) : ℝ :=
  outProb (U.mulVec (startVec n a x)) o (parity x)

/-- The L2 operator norm of a matrix on (ℂ²)^{⊗N}, via the star algebra
equivalence with continuous linear maps of Euclidean space. -/
noncomputable def opNorm {N : ℕ} (M : Op N) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Basis N) (𝕜 := ℂ) M‖

/-! ## Paper 1: localization (`localization.tex`) -/

namespace Localization

/-- A gate of the localization model: an arbitrary one-qubit unitary on qubit k,
or a Toffoli gate with a control set C (any size, zero allowed) and target a ∉ C. -/
inductive Gate (N : ℕ) where
  | one (k : Fin N) (u : Matrix Bool Bool ℂ) (hu : u.conjTranspose * u = 1) : Gate N
  | toff (C : Finset (Fin N)) (a : Fin N) (ha : a ∉ C) : Gate N

/-- The support of a gate: the qubits it acts on. -/
def Gate.support {N : ℕ} : Gate N → Finset (Fin N)
  | .one k _ _ => {k}
  | .toff C a _ => insert a C

/-- The operator of a gate on the 2^N-dimensional space. -/
def Gate.op {N : ℕ} : Gate N → Op N
  | .one k u _ => oneQubitOp k u
  | .toff C a _ => toffoliOp C a

/-- A circuit of the localization model. -/
abbrev Circuit (N : ℕ) : Type := List (List (Gate N))

/-- A product of one-qubit unitaries: L = ⊗_k u_k with each u_k unitary. -/
def IsProdUnitary {N : ℕ} (L : Op N) : Prop :=
  ∃ u : Fin N → Matrix Bool Bool ℂ, (∀ k, (u k).conjTranspose * u k = 1) ∧ L = prodMat u

/-- A reflection gate I - 2A, where A is the product projection on the finite
support S whose factor on each qubit i ∈ S is the rank-one projection onto v i with
unit norm. The empty S is allowed and gives A = I. -/
structure Refl (N : ℕ) where
  S : Finset (Fin N)
  v : Fin N → Bool → ℂ
  unit : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1

/-- The operator I - 2A of a reflection gate. -/
def Refl.op {N : ℕ} (g : Refl N) : Op N :=
  1 - (2 : ℂ) • tensorOn g.S (fun i => rankOne (g.v i))

/-- A reflection layer: reflection gates with pairwise disjoint supports. -/
def IsReflLayer {N : ℕ} (R : List (Refl N)) : Prop :=
  R.Pairwise (fun g h => Disjoint g.S h.S)

/-- The operator of a reflection layer, the product of its gates. -/
def reflLayerOp {N : ℕ} (R : List (Refl N)) : Op N :=
  (R.map Refl.op).prod

/-- The class 𝒰_d(N) in the normal form (L_d R_d) ⋯ (L_1 R_1) L_0, with each L_j a
product of one-qubit unitaries and each R_j a reflection layer (identity layers
allowed). Defined by recursion on d: 𝒰_0 is the set of products of one-qubit
unitaries, and 𝒰_{d+1} consists of (L R) A with A ∈ 𝒰_d. -/
def NF (N : ℕ) : ℕ → Set (Op N)
  | 0 => {U | IsProdUnitary U}
  | d + 1 => {U | ∃ A ∈ NF N d, ∃ L : Op N, IsProdUnitary L ∧
      ∃ R : List (Refl N), IsReflLayer R ∧ U = (L * reflLayerOp R) * A}

/-- A count M = Σ_{i ∈ S} (I - |v_i⟩⟨v_i|)_i on (ℂ²)^{⊗N}: a set S of qubits with
unit reference vectors v_i, one per qubit. -/
structure Count (N : ℕ) where
  S : Finset (Fin N)
  v : Fin N → Bool → ℂ
  unit : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1

/-- The spectral projection [M = 0] of a count: the product of the rank-one
projections |v_i⟩⟨v_i| over i ∈ S (only the empty subset T contributes). -/
def countEq0 {N : ℕ} (M : Count N) : Op N :=
  tensorOn M.S (fun i => rankOne (M.v i))

/-- The spectral projection [M ≥ r] of a count: the sum over subsets T ⊆ S with
|T| ≥ r of Π_{i ∈ T} (I - |v_i⟩⟨v_i|) Π_{i ∈ S \ T} |v_i⟩⟨v_i|. Here T is the set of
summands whose eigenvalue is 1. -/
noncomputable def countGE {N : ℕ} (M : Count N) (r : ℝ) : Op N :=
  ∑ T ∈ M.S.powerset.filter (fun T => r ≤ (T.card : ℝ)),
    tensorOn M.S (fun i => if i ∈ T then 1 - rankOne (M.v i) else rankOne (M.v i))

/-- Theorem thm:localization, for integer d ≥ 0 and reals 0 ≤ s < t: for all
sufficiently large N (threshold depending only on d, s, t), every U ∈ 𝒰_d(N) and
every pair of counts M, D satisfy ‖[M ≥ N^t] U [D = 0] U† [M = 0]‖ ≤ exp(-N^s). -/
theorem thm_localization (d : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ U ∈ NF N d, ∀ M D : Count N,
      opNorm (countGE M ((N : ℝ) ^ t) * U * countEq0 D * U.conjTranspose * countEq0 M)
        ≤ Real.exp (-((N : ℝ) ^ s)) := by
  sorry

/-- Theorem thm:parity (localization). For integer d ≥ 0, real c ≥ 1 and
0 < ε ≤ 1/2: for all sufficiently large n (threshold n₀ chosen first), every circuit
of depth at most d on n inputs and at most n^c total qubits, and every output
qubit, has an input x on which the success probability is less than 1/2 + ε. -/
theorem thm_parity (d : ℕ) (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ∀ circ : Circuit (n + a),
      ValidCircuit Gate.support circ → circ.length ≤ d →
      ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        successOf (circuitOp (n + a) Gate.op circ) o x < 1 / 2 + ε := by
  sorry

/-- The sentence after thm:parity: with ε = 1/6 the success threshold is 2/3,
since 1/2 + 1/6 = 2/3. -/
theorem thm_parity_two_thirds (d : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ∀ circ : Circuit (n + a),
      ValidCircuit Gate.support circ → circ.length ≤ d →
      ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        successOf (circuitOp (n + a) Gate.op circ) o x < 2 / 3 := by
  sorry

end Localization

/-! ## Paper 2: regular trajectories (`trajectories.tex`) -/

namespace Trajectories

/-- A gate of the trajectories model: an arbitrary one-qubit unitary, or a
generalized Toffoli gate with t ≥ 1 distinct controls (nonempty control set) and a
distinct target a ∉ C. -/
inductive Gate (N : ℕ) where
  | one (k : Fin N) (u : Matrix Bool Bool ℂ) (hu : u.conjTranspose * u = 1) : Gate N
  | toff (C : Finset (Fin N)) (a : Fin N) (hC : C.Nonempty) (ha : a ∉ C) : Gate N

/-- The support of a gate: the qubits it acts on. -/
def Gate.support {N : ℕ} : Gate N → Finset (Fin N)
  | .one k _ _ => {k}
  | .toff C a _ _ => insert a C

/-- The operator of a gate on the 2^N-dimensional space. -/
def Gate.op {N : ℕ} : Gate N → Op N
  | .one k u _ => oneQubitOp k u
  | .toff C a _ _ => toffoliOp C a

/-- A circuit of the trajectories model. -/
abbrev Circuit (N : ℕ) : Type := List (List (Gate N))

/-- Theorem thm:parity (trajectories). For positive integers d, k, C and a real
0 < ε ≤ 1/2, there is n₀ depending only on d, k, C, ε such that for every n ≥ n₀,
every allowed circuit of depth at most d on at most C (n+1)^k total qubits has an
input x on which its answer equals PARITY(x) with probability strictly less than
1/2 + ε. Here the answer is the measured output qubit, which may be an input qubit. -/
theorem thm_parity (d k C : ℕ) (hd : 0 < d) (hk : 0 < k) (hC : 0 < C)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ∀ circ : Circuit (n + a),
      ValidCircuit Gate.support circ → circ.length ≤ d →
      n + a ≤ C * (n + 1) ^ k →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        successOf (circuitOp (n + a) Gate.op circ) o x < 1 / 2 + ε := by
  sorry

/-- The specialization ε = 1/6 of thm:parity (trajectories): the success probability
is strictly below 2/3, since 1/2 + 1/6 = 2/3. -/
theorem thm_parity_sixth (d k C : ℕ) (hd : 0 < d) (hk : 0 < k) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℕ, ∀ circ : Circuit (n + a),
      ValidCircuit Gate.support circ → circ.length ≤ d →
      n + a ≤ C * (n + 1) ^ k →
      ∀ o : Fin (n + a), ∃ x : Fin n → Bool,
        successOf (circuitOp (n + a) Gate.op circ) o x < 2 / 3 := by
  sorry

end Trajectories

end QACParity

end ReaderC

/-
Ambiguities and choices (qacparity family, reader C).

Shared
* Qubits and basis. The N qubits are indexed by Fin N; a basis state is a function
  Fin N → Bool. Operators are Matrix (Fin N → Bool) (Fin N → Bool) ℂ, so the Hilbert
  space is (ℂ²)^{⊗N} with the qubit order given by the index order. A one-qubit
  matrix on qubit k is embedded by prodMat (identity on the other qubits). The
  operator of a gate on the whole space is therefore a Kronecker-type product.
* Start state. Inputs are the first n qubits (Fin.castAdd) and ancillas the last a
  qubits (Fin.natAdd), with total N = n + a, so no ℕ subtraction is used. Ancillas
  start in |0⟩, the input in |x⟩.
* Output. The success probability uses outProb: the Born-rule probability that the
  designated qubit o reads the value PARITY(x), summed over all other registers
  (their final state is discarded). The input need not be preserved. The output qubit
  may be an input qubit.
* PARITY. parity x = true iff the number of ones in x is odd, a Bool; it is compared
  with the measured Bool.
* Layers and circuits. A layer is a list of gates with pairwise disjoint supports
  (Disjoint on Finset (Fin N)), and its operator is the product of its gate operators
  (commuting, so the order is irrelevant). A circuit is a list of layers in temporal
  order; circuitOp multiplies the layer operators with the first layer acting first.
  The depth is the number of layers (circ.length).
* Norm. opNorm is the L2 operator norm, via Matrix.toEuclideanCLM (the orthonormal
  basis of the standard Euclidean structure on Fin N → Bool). Never the entrywise
  or linfty norm.
* Products over the empty set and empty layers. A layer may be empty (identity layer).
  An empty circuit is the identity.
* Real powers. (n : ℝ) ^ c and (N : ℝ) ^ t, (N : ℝ) ^ s are Real.rpow of a natural
  cast with a positive base for the n, N that matter (the threshold is chosen after
  the circuit's parameters and before n, so the small-n cases are not claimed).
* Quantifier order. In each parity theorem, the threshold n₀ is existentially chosen
  from the parameters first; then n; then the number of ancillas a and the circuit;
  then the output qubit o; and the bad input x is last. The localization threshold is
  uniform in U, M and D.

Localization (localization.tex)
* Gate set. One-qubit unitaries (any unitary u with u† u = 1) and Toffoli gates with
  any control set C (zero controls allowed, so that the one-control-free case is the
  X gate), distinct target a ∉ C. Each gate has unit cost; depth counts layers.
* Reflection layers in NF. A reflection gate I - 2A has A the product projection
  with rank-one factor |v_i⟩⟨v_i| on each qubit of its support S. The empty S (A = I,
  gate = -I) is allowed, as the printed "empty product is I" suggests. Consecutive
  reflection layers are the R_j, and an empty list is the identity layer.
* Normal form. NF N d is defined by recursion, with
  NF 0 = products of one-qubit unitaries and NF (d+1) = {(L R) A : A ∈ NF d, L a
  product of one-qubit unitaries, R a reflection layer}. This gives
  (L_d R_d) ⋯ (L_1 R_1) L_0 as printed. The one-qubit gates in L_j are on all qubits
  (tensor products with identity), and are unitary.
* Counts. A count M is the data (S, v) with unit reference vectors on S. The
  summands I - |v_i⟩⟨v_i| on distinct qubits commute, so the spectral projections are
  defined combinatorially. [M = 0] = Π_{i∈S} |v_i⟩⟨v_i| (countEq0). [M ≥ r] is the sum
  over subsets T ⊆ S with |T| ≥ r of Π_{i∈T} (I - |v_i⟩⟨v_i|) Π_{i∈S∖T} |v_i⟩⟨v_i|
  (countGE), with T the set of summands equal to 1 (the eigenvalue of M is |T|).
  This is exactly the spectral projection onto {M ≥ r} because the eigenvalue of M on
  the image of the terms with set T is |T|.
* Threshold. thm_localization has ∃ N₀ before ∀ N, and no bound on the circuit or the
  counts is needed for N ≥ N₀. The localization exponent pair (s, t) with 0 ≤ s < t
  is as printed; t > 1 is handled by the paper's remark that [M ≥ N^t] = 0 for N > 1.
* Two thresholds. thm_parity (localization) has the circuit quantified after n and the
  bad input after the circuit, as the brief asks. thm_parity_two_thirds is the
  specialization ε = 1/6 with threshold 2/3, written as < 2/3 since 1/2 + 1/6 = 2/3.
  The localization thm_parity uses the real c ≥ 1 and the bound n + a ≤ n^c.

Trajectories (trajectories.tex)
* Gate set. One-qubit unitaries and generalized Toffoli gates with nonempty control
  set C (t ≥ 1 distinct controls) and a target a ∉ C. Zero-control gates are excluded
  in this model, unlike Localization.Gate.
* Size. C (n+1)^k with natural-number arithmetic (no real power); n + a is the total
  qubit count with a ancillas, so the bound is an inequality in ℕ.
* Output. The designated output qubit may be an input qubit, and all other registers
  may be discarded (the probability is summed over them).
* Specialization. thm_parity_sixth has ε = 1/6, written as < 2/3 (1/2 + 1/6 = 2/3).
* Positivity. d, k, C are positive integers (hd, hk, hC), as printed. The threshold
  n₀ depends only on d, k, C, ε because it is quantified after them.
-/

end WrapC
