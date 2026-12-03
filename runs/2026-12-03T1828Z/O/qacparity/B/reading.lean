import Mathlib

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
