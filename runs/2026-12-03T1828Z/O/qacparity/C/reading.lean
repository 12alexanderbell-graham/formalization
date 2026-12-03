import Mathlib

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
