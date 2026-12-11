import Mathlib

/-!
# Blind reading C of Part 1 headline claims (paper: "Galactic quasi-polynomial quantum
algorithms for integral and module lattices", Part 1, Theorems 1.1, 1.4, Corollary 1.5)

Everything below is a reading of the excerpt pages 1-12 only. No claim is proved.
`sorry` occurs only in the six claim theorems. All definitions are complete.
-/

open scoped ENNReal
open Matrix

namespace ReaderLat1C

noncomputable section

/-! ## 1. Bit lengths -/

/-- Number of bits of a natural number `n` (`n = 0` counts as one bit). -/
def bitsNat (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Bit length of an integer: magnitude plus one sign bit. -/
def bitsInt (z : ℤ) : ℕ := bitsNat z.natAbs + 1

/-- Bit length of a rational `num/den` (numerator with sign, denominator). -/
def bitsRat (q : ℚ) : ℕ := bitsInt q.num + bitsNat q.den

def gramBits {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : ℕ := ∑ i, ∑ j, bitsInt (G i j)
def ratMatBits {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) : ℕ := ∑ i, ∑ j, bitsRat (S i j)
def listBits (v : List ℤ) : ℕ := (v.map bitsInt).sum
def frBits (fr : List (List ℤ)) : ℕ := (fr.map listBits).sum
def ratListBits (c : List ℚ) : ℕ := (c.map bitsRat).sum

/-! ## 2. Encodings of vectors, matrices and lattices

Integer vectors and families are given as `List (List ℤ)`; entries outside the list default to 0,
and the claims check the lengths explicitly. -/

def entryL (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0
def famVec {m : ℕ} (L : List (List ℤ)) (i : Fin m) : Fin m → ℤ := fun j => entryL L i j
def matOfL {m : ℕ} (L : List (List ℤ)) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => entryL L i j
def vecOf {m : ℕ} (v : List ℤ) : Fin m → ℤ := fun j => v.getD j 0
def ratVec {m : ℕ} (c : List ℚ) : Fin m → ℚ := fun j => c.getD j 0

/-- Gram matrix of a lattice, viewed over `ℚ`. A lattice `Λ` of rank `m` is given by its Gram
matrix `G` on a basis `e_1, …, e_m`; the coordinates of a vector of `Λ` are in `ℤ^m`, those of a
vector of `Λ_ℚ` in `ℚ^m`. The form is `b(x, y) = xᵀ G y`. -/
def Gq {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℚ := G.map (fun z => (z : ℚ))

def qform {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (y z : Fin m → ℚ) : ℚ := dotProduct y (M *ᵥ z)

/-- The norm of a vector is `b(y,y)^{1/2}` (Definition 1.2), not `b(y,y)`. -/
def qnorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (y : Fin m → ℚ) : ℝ :=
  Real.sqrt (((qform M y y : ℚ)) : ℝ)

/-- Positive definite integral form: the rational Gram matrix is positive definite. -/
def PosDefZ {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : Prop := Matrix.PosDef (Gq G)

/-- The form `b` on integer coordinates (values in `ℤ` since `G` is integral). -/
def ip {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (x y : Fin m → ℤ) : ℤ := dotProduct x (G *ᵥ y)

/-- Representation of a vector `y ∈ Λ♯`: the integers `w = G y` (that is, `b(y, e_i)`).
Since `G` is invertible over `ℚ`, `w ↦ G⁻¹ w` is a bijection `ℤ^m → Λ♯`. -/
def dualVec {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) : Fin m → ℚ :=
  (Gq G)⁻¹ *ᵥ (fun i => ((w i : ℤ) : ℚ))

/-- A full-rank set in `Λ♯` of norm at most `B`, given by the family `fr` of integer
representations `w_i = G χ_i`. Full rank: the `m` vectors `χ_i = G⁻¹ w_i` are linearly
independent over `ℚ`. Norm of the family: the largest `b(χ_i,χ_i)^{1/2}`; "at most `B`" means
every member has norm at most `B`. -/
def FullRankShort {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (fr : List (List ℤ)) (B : ℝ) : Prop :=
  fr.length = m ∧ (∀ r ∈ fr, r.length = m) ∧
  LinearIndependent ℚ (fun i : Fin m => dualVec G (famVec fr i)) ∧
  ∀ i : Fin m, qnorm (Gq G) (dualVec G (famVec fr i)) ≤ B

/-- Coordinates of `v ∈ ℤ^m` viewed in `ℚ^m`. -/
def castV {m : ℕ} (p : Fin m → ℤ) : Fin m → ℚ := fun j => ((p j : ℤ) : ℚ)

/-- `ℚ`-span of a sublattice (`P_ℚ`). -/
def qSpan {m : ℕ} (P : Submodule ℤ (Fin m → ℤ)) : Submodule ℚ (Fin m → ℚ) :=
  Submodule.span ℚ {y | ∃ p ∈ P, y = castV p}

/-- The dual `P♯ = {y ∈ P_ℚ : b(y, P) ⊆ ℤ}` of a sublattice `P ⊆ Λ`. -/
def dualSub {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℤ)) :
    Set (Fin m → ℚ) :=
  {y | y ∈ qSpan P ∧ ∀ p ∈ P, ∃ k : ℤ, qform (Gq G) y (castV p) = (k : ℚ)}

/-- `P` is unimodular: `P♯ = P` (integrality of `P` is automatic, since `G` is integral). -/
def IsUnimodularSub {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℤ)) : Prop :=
  ∀ y : Fin m → ℚ, y ∈ dualSub G P ↔ ∃ p ∈ P, y = castV p

/-- `Q` is an orthogonal summand of `P`: `Q ≤ P` and `P = Q ⊥ (P ∩ Q^⊥)`.
We use `P = ⊤` for orthogonal summands of `Λ` itself. -/
def IsOrthSummandIn {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (P Q : Submodule ℤ (Fin m → ℤ)) : Prop :=
  Q ≤ P ∧ ∀ x ∈ P, ∃ q ∈ Q, ∀ r ∈ Q, ip G r (x - q) = 0

/-- Indecomposable lattice (Definition 1.2): nonzero, and its only orthogonal summands are `0`
and itself. -/
def IsIndecompSub {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℤ)) : Prop :=
  P ≠ ⊥ ∧ ∀ Q : Submodule ℤ (Fin m → ℤ), IsOrthSummandIn G P Q → Q = ⊥ ∨ Q = P

/-- Unimodular orthogonal summand of `Λ = ℤ^m`. -/
def IsUnimodularSummand {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (P : Submodule ℤ (Fin m → ℤ)) :
    Prop :=
  IsOrthSummandIn G ⊤ P ∧ IsUnimodularSub G P

/-- The sublattice generated by a list of integer vectors. -/
def spanOf {m : ℕ} (S : List (List ℤ)) : Submodule ℤ (Fin m → ℤ) :=
  Submodule.span ℤ {v | ∃ r ∈ S, vecOf (m := m) r = v}

/-- A list of summands (each given by generators) is pairwise orthogonal. -/
def PairOrth {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (L : List (List (List ℤ))) : Prop :=
  (L.map (fun S => spanOf (m := m) S)).Pairwise
    (fun P Q => ∀ p ∈ P, ∀ q ∈ Q, ip G p q = 0)

/-- The list is exactly the set of indecomposable unimodular summands. -/
def GoodList {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (L : List (List (List ℤ))) : Prop :=
  (∀ S ∈ L, IsIndecompSub G (spanOf (m := m) S)) ∧
  ∀ P : Submodule ℤ (Fin m → ℤ),
    (IsUnimodularSummand G P ∧ IsIndecompSub G P) ↔ ∃ S ∈ L, spanOf (m := m) S = P

/-! ## 3. Gaussian data: symmetric operators, width, discrete Gaussians, statistical distance -/

/-- `Σ` (rational matrix in the basis) is symmetric and positive definite with respect to `b`:
`b(Σx, y) = b(x, Σy)` is `Σᵀ G = G Σ`, and `b(Σx, x) > 0` for `x ≠ 0` is `GΣ` positive definite. -/
def SymPD {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  Matrix.transpose S * Gq G = Gq G * S ∧ Matrix.PosDef (Gq G * S)

/-- Largest eigenvalue `‖A‖` of an operator `A` that is symmetric with respect to `b`, computed
as the supremum of the Rayleigh quotient `b(Ax,x)/b(x,x)` over nonzero real `x`. For a
self-adjoint operator this is the largest eigenvalue; the supremum is finite. -/
def opNorm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ⨆ x : {x : Fin m → ℝ // x ≠ 0},
    dotProduct (A *ᵥ x.1) ((G.map (fun z : ℤ => (z : ℝ))) *ᵥ x.1) /
      dotProduct x.1 ((G.map (fun z : ℤ => (z : ℝ))) *ᵥ x.1)

/-- Condition (Width): `(Tr Σ⁻¹)^{1/2} + (4 ln(8/ε) ‖Σ⁻¹‖)^{1/2} ≤ (2π)^{1/2}`.
`ln` is `Real.log`, the natural logarithm. -/
def widthOK {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) : Prop :=
  Real.sqrt (Matrix.trace ((S⁻¹).map (fun z : ℚ => (z : ℝ)))) +
    Real.sqrt (4 * Real.log (8 / (ε : ℝ)) * opNorm G ((S⁻¹).map (fun z : ℚ => (z : ℝ)))) ≤
    Real.sqrt (2 * Real.pi)

/-- Unnormalised weight `exp(-π b(y-c, Σ⁻¹(y-c)))` at `y = G⁻¹ w`, for `w ∈ ℤ^m`
(the element `y` of `Λ♯` is represented by `w = G y`). -/
def gaussW {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ)
    (w : Fin m → ℤ) : ℝ :=
  Real.exp (-Real.pi * ((qform (Gq G) (dualVec G w - c) (S⁻¹ *ᵥ (dualVec G w - c)) : ℚ) : ℝ))

/-- Normalising constant: the sum over all of `Λ♯`. -/
def gaussNorm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) :
    ℝ :=
  ∑' v : Fin m → ℤ, gaussW G S c v

/-- The discrete Gaussian `D_{Λ♯, √Σ, c}` (Definition 1.3), as a probability on the
representations `w ∈ ℤ^m` of `Λ♯`. -/
def gaussDist {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ)
    (w : Fin m → ℤ) : ℝ :=
  gaussW G S c w / gaussNorm G S c

/-- Statistical distance `½ Σ |p - q|` between two (sub-)distributions on `ℤ^m`. -/
def statDist {m : ℕ} (p q : (Fin m → ℤ) → ℝ) : ℝ := (1 / 2) * ∑' w, |p w - q w|

/-! ## 4. The algorithm model

A quantum algorithm (Definition A.8) run on an input `x : I` ends in one execution `e : Ex O`:
`out = none` if it does not halt, otherwise `out = some o`; `steps` is the number of elementary
steps (bit operations, gates, measurements); `qubits` is the number of qubits of its circuits.
A quantum algorithm is a map sending each input to the probability distribution of its
execution (over the random bits and measurement outcomes). -/

structure Ex (O : Type) where
  out : Option O
  steps : ℕ
  qubits : ℕ

abbrev QAlg (I O : Type) := I → PMF (Ex O)

/-- Expected number of steps, over the internal randomness of one run on `x`. -/
def expSteps {I O : Type} (A : QAlg I O) (x : I) : ℝ≥0∞ :=
  ∑' e : Ex O, (A x) e * (e.steps : ℝ≥0∞)

/-- Las Vegas: on every input in `Dom` the algorithm terminates with probability one and,
whenever it terminates, the output satisfies `Valid`. -/
def IsLasVegas {I O : Type} (A : QAlg I O) (Dom : I → Prop) (Valid : I → O → Prop) : Prop :=
  ∀ x, Dom x → (A x).toOuterMeasure {e | e.out = none} = 0 ∧
    ∀ e ∈ (A x).support, ∀ o, e.out = some o → Valid x o

/-- Worst case: every execution on `Dom` halts in at most `T x` steps. -/
def StepsWithin {I O : Type} (A : QAlg I O) (Dom : I → Prop) (T : I → ℝ) : Prop :=
  ∀ x, Dom x → ∀ e ∈ (A x).support, e.out ≠ none ∧ (e.steps : ℝ) ≤ T x

/-- Expected number of steps is at most `T x` (Las Vegas expectation). -/
def ExpStepsWithin {I O : Type} (A : QAlg I O) (Dom : I → Prop) (T : I → ℝ) : Prop :=
  ∀ x, Dom x → expSteps A x ≤ ENNReal.ofReal (T x)

/-- Every execution on `Dom` uses at most `Q x` qubits (the number of qubits is a maximum over
the circuits, so it is a worst-case quantity). -/
def QubitsWithin {I O : Type} (A : QAlg I O) (Dom : I → Prop) (Q : I → ℝ) : Prop :=
  ∀ x, Dom x → ∀ e ∈ (A x).support, (e.qubits : ℝ) ≤ Q x

/-- Probability of an event for one run of `A` on `x`. -/
def prob {I O : Type} (A : QAlg I O) (x : I) (S : Set (Ex O)) : ℝ≥0∞ := (A x).toOuterMeasure S

/-- The bound `𝒯(m, β) = m^{4 log m + 4 log log 4m} β^{C_T}` (equation (1.1)).
Here `log = log₂` (`Real.logb 2`). For `m ≥ 1` the inner logarithms are at arguments ≥ 2,
so no junk value arises. `C_T` is a real constant that is quantified existentially in each claim. -/
def Tb (CT : ℝ) (m β : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * Real.logb 2 (m : ℝ) + 4 * Real.logb 2 (Real.logb 2 (4 * (m : ℝ)))) *
    (β : ℝ) ^ CT

/-! ## 5. Inputs and domains -/

/-- Input of Theorem 1.1 and Theorem 1.4(a): parameter `β` and an integral Gram matrix `G`. -/
structure GramIn where
  β : ℕ
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ

/-- Theorem 1.1: `G` is the Gram matrix of a basis of a lattice isometric to `ℤ^m`, that is
`G = Vᵀ V` for some `V ∈ GL_m(ℤ)` (the columns of `V` are the images of the basis vectors). -/
def Dom11 (x : GramIn) : Prop :=
  2 ≤ x.β ∧ 1 ≤ x.m ∧ gramBits x.G ≤ x.β ∧
    ∃ V : Matrix (Fin x.m) (Fin x.m) ℤ, IsUnit V.det ∧ x.G = Matrix.transpose V * V

/-- Output of Theorem 1.1: a matrix `U` (list of rows) with `U ∈ GL_m(ℤ)` and `UᵀGU = I`. -/
def Valid11 (x : GramIn) (L : List (List ℤ)) : Prop :=
  L.length = x.m ∧ (∀ r ∈ L, r.length = x.m) ∧
    IsUnit (matOfL (m := x.m) L).det ∧
    Matrix.transpose (matOfL (m := x.m) L) * x.G * matOfL (m := x.m) L = 1

/-- Theorem 1.4(a) input domain: positive definite integral Gram matrix of rank `m ≥ 1`,
`β ≥ 2`, and bit length at most `β`. -/
def DomA (x : GramIn) : Prop :=
  2 ≤ x.β ∧ 1 ≤ x.m ∧ gramBits x.G ≤ x.β ∧ PosDefZ x.G

/-- Output of Theorem 1.4(a): a full-rank set in `Λ♯` of norm at most `12 m`. -/
def ValidA (x : GramIn) (L : List (List ℤ)) : Prop :=
  FullRankShort x.G L (12 * (x.m : ℝ))

/-- Input of Theorems 1.4(b)-(d): Gram data, a full-rank set (as integer representations) and
`ε`. -/
structure FRIn where
  β : ℕ
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  fr : List (List ℤ)
  ε : ℚ

def FRIn.bits (x : FRIn) : ℕ := gramBits x.G + frBits x.fr + bitsRat x.ε

/-- Common domain of Theorems 1.4(b)-(d) (without `t`, `Σ`, `c`). -/
def DomFR (x : FRIn) : Prop :=
  2 ≤ x.β ∧ 1 ≤ x.m ∧ x.bits ≤ x.β ∧ PosDefZ x.G ∧ 0 < x.ε ∧ x.ε ≤ 1 / 2 ∧
    FullRankShort x.G x.fr (12 * (x.m : ℝ))

/-- Input of Theorem 1.4(b): the Theorem 1.4 data together with a rational target `t ∈ Λ_ℚ`
(given by coordinates). -/
structure DecIn where
  base : FRIn
  t : List ℚ

def DecIn.bits (x : DecIn) : ℕ := x.base.bits + ratListBits x.t

def DomDec (x : DecIn) : Prop :=
  DomFR x.base ∧ x.t.length = x.base.m ∧ x.bits ≤ x.base.β

/-- `v ∈ Λ` (integer coordinates) satisfies `‖v - t‖ < 1/2`. -/
def near (x : DecIn) (v : List ℤ) : Prop :=
  v.length = x.base.m ∧
    qnorm (Gq x.base.G)
      (fun j => (((vecOf (m := x.base.m) v) j : ℤ) : ℚ) - ratVec (m := x.base.m) x.t j) < 1 / 2

/-- Input of Theorem 1.4(c): the Theorem 1.4 data, a rational matrix `S = Σ`, and a rational
center `c ∈ Λ_ℚ` (coordinates). -/
structure GaussIn where
  base : FRIn
  S : Matrix (Fin base.m) (Fin base.m) ℚ
  c : List ℚ

def GaussIn.bits (x : GaussIn) : ℕ := x.base.bits + ratMatBits x.S + ratListBits x.c

def DomGauss (x : GaussIn) : Prop :=
  DomFR x.base ∧ x.bits ≤ x.base.β ∧ x.c.length = x.base.m ∧
    SymPD x.base.G x.S ∧ widthOK x.base.G x.S x.base.ε

/-- Input of Corollary 1.5(b): `(G, Σ, c, ε)` and the advice string `χ` produced by `A₀`. -/
structure CorIn where
  β : ℕ
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  S : Matrix (Fin m) (Fin m) ℚ
  c : List ℚ
  ε : ℚ
  χ : List Bool

/-- Domain of the Gaussian part of Corollary 1.5 on `(G, Σ, c, ε)`; the bit bound `β` covers
`G, Σ, c, ε` but not the advice string `χ`. -/
def DomSig (x : CorIn) : Prop :=
  2 ≤ x.β ∧ 1 ≤ x.m ∧ gramBits x.G + ratMatBits x.S + ratListBits x.c + bitsRat x.ε ≤ x.β ∧
    PosDefZ x.G ∧ 0 < x.ε ∧ x.ε ≤ 1 / 2 ∧ x.c.length = x.m ∧
    SymPD x.G x.S ∧ widthOK x.G x.S x.ε

/-- `χ` is an advice string that `A₀` outputs on Gram matrix `gi`. -/
def advised (A0 : QAlg GramIn (List Bool)) (gi : GramIn) (χ : List Bool) : Prop :=
  ∃ e ∈ (A0 gi).support, e.out = some χ

/-- Probability of a single outcome `o` (`none` = non-halting) of one run of `A` on `x`. -/
def singleP {I : Type} (A : QAlg I (List ℤ)) (x : I) (o : Option (List ℤ)) : ℝ :=
  ((A x).toOuterMeasure {e | e.out = o}).toReal

/-- Probability of a history of outcomes of independent runs of `A` on `x`
(Convention A.9: fresh random bits, so the joint law is the product). -/
def histP {I : Type} (A : QAlg I (List ℤ)) (x : I) (h : List (Option (List ℤ))) : ℝ :=
  (h.map (singleP A x)).prod

/-- Conditional probability of the next output `w` of `A` on `x` given the history `h`. -/
def condW {m : ℕ} {I : Type} (A : QAlg I (List ℤ)) (x : I) (h : List (Option (List ℤ)))
    (w : Fin m → ℤ) : ℝ :=
  histP A x (h ++ [some (List.ofFn w)]) / histP A x h

/-- Output probability of `w` (as a list) by one run. -/
def outProb {I : Type} (A : QAlg I (List ℤ)) (x : I) (m : ℕ) (w : Fin m → ℤ) : ℝ :=
  ((A x).toOuterMeasure {e | e.out = some (List.ofFn w)}).toReal

/-! ## 6. Claims -/

/-- Theorem 1.1 (rotations of `ℤ^m`). Quantifiers: one `C_T` and one algorithm `A` for all
`β, m, G`; expected steps and qubits (worst case) at most `𝒯(m, β)`. -/
theorem reading_thm_1_1 :
    ∃ CT : ℝ, ∃ A : QAlg GramIn (List (List ℤ)),
      IsLasVegas A Dom11 Valid11 ∧
      ExpStepsWithin A Dom11 (fun x => Tb CT x.m x.β) ∧
      QubitsWithin A Dom11 (fun x => Tb CT x.m x.β) := sorry

/-- Theorem 1.4(a) (short dual vectors). -/
theorem reading_thm_1_4a :
    ∃ CT : ℝ, ∃ A : QAlg GramIn (List (List ℤ)),
      IsLasVegas A DomA ValidA ∧
      ExpStepsWithin A DomA (fun x => Tb CT x.m x.β) ∧
      QubitsWithin A DomA (fun x => Tb CT x.m x.β) := sorry

/-- Theorem 1.4(b) (decoding up to distance `1/2`). Worst-case steps `𝒯(m,β)`; every returned
point is within `1/2` of `t`; if such a point `v` exists it is unique and it is returned with
probability at least `1 - ε`. -/
theorem reading_thm_1_4b :
    ∃ CT : ℝ, ∃ A : QAlg DecIn (Option (List ℤ)),
      StepsWithin A DomDec (fun x => Tb CT x.base.m x.base.β) ∧
      ∀ x, DomDec x →
        (∀ e ∈ (A x).support, ∀ L, e.out = some (some L) → near x L) ∧
        (∀ v w, near x v → near x w → v = w) ∧
        (∀ v, near x v →
          ENNReal.ofReal (1 - (x.base.ε : ℝ)) ≤ prob A x {e | e.out = some (some v)}) := sorry

/-- Theorem 1.4(c) (Gaussian sampling). Worst-case steps and qubits `𝒯(m,β)`; the output
distribution is within statistical distance `ε` of `D_{Λ♯,√Σ,c}`. -/
theorem reading_thm_1_4c :
    ∃ CT : ℝ, ∃ A : QAlg GaussIn (List ℤ),
      StepsWithin A DomGauss (fun x => Tb CT x.base.m x.base.β) ∧
      QubitsWithin A DomGauss (fun x => Tb CT x.base.m x.base.β) ∧
      ∀ x, DomGauss x →
        statDist (outProb A x x.base.m) (gaussDist x.base.G x.S (ratVec x.c)) ≤
          (x.base.ε : ℝ) := sorry

/-- Theorem 1.4(d) (unimodular summands). Worst-case steps and qubits `𝒯(m,β)`; every returned
list consists of pairwise orthogonal unimodular summands; with probability at least `1 - ε` the
list consists of all indecomposable unimodular summands. -/
theorem reading_thm_1_4d :
    ∃ CT : ℝ, ∃ A : QAlg FRIn (List (List (List ℤ))),
      StepsWithin A DomFR (fun x => Tb CT x.m x.β) ∧
      QubitsWithin A DomFR (fun x => Tb CT x.m x.β) ∧
      ∀ x, DomFR x →
        (∀ e ∈ (A x).support, ∀ L, e.out = some L →
          PairOrth x.G L ∧ ∀ S ∈ L, IsUnimodularSummand x.G (spanOf (m := x.m) S)) ∧
        ENNReal.ofReal (1 - (x.ε : ℝ)) ≤
          prob A x {e | ∃ L, e.out = some L ∧ GoodList x.G L} := sorry

/-- Corollary 1.5 (Gaussian sampler). `A₀` (advice, expected steps and qubits `𝒯(m,β)`, advice
of polynomially many bits in `β`). `A₁` (worst-case steps and qubits `𝒯(m,β)`; output
integer representations of poly(β) bits). For every advice string `χ` that `A₀` can output, and
for every history of previous executions of `A₁` with positive probability, the conditional
distribution of the next output is within statistical distance `ε` of `D_{Λ♯,√Σ,c}`. -/
theorem reading_cor_1_5 :
    ∃ CT : ℝ, ∃ A0 : QAlg GramIn (List Bool), ∃ A1 : QAlg CorIn (List ℤ),
      ExpStepsWithin A0 DomA (fun x => Tb CT x.m x.β) ∧
      QubitsWithin A0 DomA (fun x => Tb CT x.m x.β) ∧
      (∃ C d : ℕ, ∀ x, DomA x → ∀ e ∈ (A0 x).support, ∀ χ, e.out = some χ →
        χ.length ≤ C * x.β ^ d + C) ∧
      StepsWithin A1 (fun x => DomSig x ∧ advised A0 ⟨x.β, x.m, x.G⟩ x.χ)
        (fun x => Tb CT x.m x.β) ∧
      QubitsWithin A1 (fun x => DomSig x ∧ advised A0 ⟨x.β, x.m, x.G⟩ x.χ)
        (fun x => Tb CT x.m x.β) ∧
      (∃ C d : ℕ, ∀ x : CorIn, (DomSig x ∧ advised A0 ⟨x.β, x.m, x.G⟩ x.χ) →
        ∀ e ∈ (A1 x).support, ∀ L, e.out = some L →
          (L.map bitsInt).sum ≤ C * x.β ^ d + C) ∧
      ∀ x : CorIn, (DomSig x ∧ advised A0 ⟨x.β, x.m, x.G⟩ x.χ) →
        ∀ h : List (Option (List ℤ)), 0 < histP A1 x h →
          statDist (condW (m := x.m) A1 x h)
            (gaussDist x.G x.S (ratVec x.c)) ≤ (x.ε : ℝ) := sorry

end

end ReaderLat1C

/-!
## Comment block: ambiguities and choices

**Algorithm model (Definition A.8).** Not formalised: the fixed finite gate set, the bit-level
step count, and the circuit/uniform-family structure. The model is an abstraction: an algorithm is
a map `QAlg I O := I → PMF (Ex O)`, and an execution records output (`none` = non-halting),
`steps` and `qubits`. Expected steps are the `ℝ≥0∞`-expectation of `steps` over one input's
randomness; worst case is "every execution in the support halts within T". Consequence (a reading
weakness, flagged): because the model imposes no computability constraint on `law`, the existential
claims (1.1, 1.4(a)-(d), 1.5) are satisfiable by non-constructive distributions with small step
counts. A faithful model would require the distribution to be produced by a uniform family of
circuits over the gate set of Definition A.8 with step counts counted in bit operations. I could not
encode that in Lean without a quantum circuit model; the claims below are therefore *weaker* than the
paper as formalised, and this is a known gap, not a claim of equivalence.

**Expectation and randomness.** The expectation (1.4(a), 1.1, 1.5(a)) is over the internal random
bits and measurement outcomes of one run on a fixed input, as in Las Vegas algorithms. There is no
distribution on inputs. Las Vegas: `P(out = none) = 0` and every output is correct. Worst-case
statements (1.4(b),(c),(d) and 1.5(b)) quantify over every execution in the support.

**Probabilities.** `prob` is the outer measure of the PMF of the output event. Theorem 1.4(c) uses
`statDist` on the output of `ℤ^m`-representations, with failure mass counted as missing mass. The
conditional statement in 1.5(b) is computed as a ratio of products of single-run probabilities
(Convention A.9, independence), which is the literal reading of "conditionally on all previous
executions"; the conditional on `χ` is realised by quantifying over every advice string in the support
of `A₀`.

**Input encoding.** Integers and rationals are bit-counted by `bitsInt`/`bitsRat` (sign plus
binary length; denominator as binary length). Lattices: a Gram matrix `G` on a basis (rank `m`).
Vectors of `Λ` are integer coordinates; vectors of `Λ_ℚ` are rational coordinates; vectors of `Λ♯`
are represented by `w = G y` (integers `b(y, e_i)`, as in Corollary 1.5(b)), which is a bijection
because `G` is invertible. Full-rank sets, outputs and summand generators are `List (List ℤ)`;
out-of-range entries default to 0 and the lengths are checked. Input size is the sum of the bit
lengths of all data, and `β ≥ 2` is an upper bound on it. The bit bound of Corollary 1.5(b) does not
include `χ` (its size is poly(β) by (a)), which is how the statement is written.

**Quantifiers.** Each claim is `∃ CT, ∃ algorithm(s), ∀ input in domain, …`. So one algorithm
works for all `m, β, Λ, ε, Σ, c` at once, and the input is quantified before the probability and the
expectation (the probability is over the algorithm's randomness for a fixed input). `C_T` is quantified
per claim as "a fixed absolute constant": the formal statement lets each claim pick its own `C_T`
(the paper picks one `C_T` in Sections 7.3 and 26.1); this is weaker than a single global constant.
Where poly(β) appears, the constants are quantified as `∃ C d : ℕ` before the input.

**Real-number details.** `log = log₂` (`Real.logb 2`), `ln = Real.log`. `𝒯(m,β) =
m^{4 log m + 4 log log 4m} β^{C_T}` with real exponents. Junk values: `m = 0` is excluded
(`1 ≤ m` in every domain), so `m^{…}` has base ≥ 1; for `m ≥ 1`, `log(4m) ≥ 2` and
`log log 4m ≥ 1`, so no `Real.logb` argument is ≤ 1, and `m = 1` gives `log 1 = 0`, `log log 4 = 1`
as the paper says. `ε ∈ (0, ½]` is a rational hypothesis (`0 < ε`, `ε ≤ 1/2`), so `8/ε ≥ 16`
and `Real.log (8/ε) > 0`. `ℕ` subtraction does not occur in the claims (`1 - ε` is computed in
`ℝ` and `ENNReal.ofReal`, which truncates at 0; since `ε ≤ ½`, `1 - ε ≥ ½` so truncation cannot
occur). Division by zero: `ratVec`/`famVec` use `getD` defaults; `qnorm` uses `Real.sqrt` of a
nonnegative value under positive definiteness, so no negative argument arises; `gaussNorm` is a
tsum that is summable under positive definiteness, so the normalisation is nonzero;
`histP A x h` in 1.5(b) is required to be positive before the ratio is taken. `opNorm` uses `⨆`,
which is a genuine finite supremum under positive definiteness (Rayleigh quotient on a finite
dimensional space); the empty case cannot occur since `m ≥ 1`. The norm of a vector is
`b(y,y)^{1/2}` as in Definition 1.2, and 'norm at most 12m' is `qnorm ≤ 12 m`.

**Specific readings.**
- Theorem 1.1: "a basis of a lattice isometric to ℤ^m" is read as `G = Vᵀ V` with `V ∈ GL_m(ℤ)`
  (images of the basis in `ℤ^m`).
- Theorem 1.4(b): "returns ... v ∈ Λ with ‖v-t‖ < ½ or 'none'": 'none' is the output `some none`,
  and non-halting (`out = none`) is excluded by the worst-case step claim.
- Theorem 1.4(c): the distribution is over the output of one run, counting failure as missing mass.
- Theorem 1.4(d): pairwise orthogonality and unimodularity hold on every halting execution; only the
  "all indecomposable" part has probability `1 - ε`.
- Corollary 1.5(a): "expected number of steps and number of qubits at most 𝒯" is read as expected
  steps for `A₀`, and qubits as a worst case over its executions. Advice bits are read as worst case.
- Corollary 1.5(b): the claim is stated for every advice string `χ₀` in the support of `A₀` and for
  every history with positive probability; `m` is the lattice rank.
- Definition 1.2 requires `Λ ≠ 0` for indecomposability; `IsIndecompSub` includes `P ≠ ⊥`.
  Integrality of a sublattice of `ℤ^m` is automatic from integrality of `G` and is not stated again.
- The "unimodular" lattice of Definition 1.2 is `P♯ = P` inside `P_ℚ`. Orthogonal summand of `Λ`
  is `Q ⊆ Λ` with `Λ = Q ⊥ (Λ ∩ Q^⊥)`, formalised as `IsOrthSummandIn G ⊤ Q`.

**Names checked in Mathlib.** `Matrix.PosDef` (LinearAlgebra/Matrix/PosDef.lean), `Matrix.trace`,
`Matrix.transpose`, `dotProduct`, `PMF.toOuterMeasure`, `PMF.support`, `Real.logb`, `Real.log`,
`Real.sqrt`, `Real.exp`, `ENNReal.ofReal`, `Submodule.span`, `LinearIndependent`, `Nat.log`.
-/
