import Mathlib

/-! Blind reading B of O105 (hardness of finding large independent sets in three-colorable graphs). -/

namespace ReaderB

/-! ## Boolean 3-CNF formulas and their binary encoding -/

/-- A literal: variable index and a sign (`neg = true` means the negated variable). -/
structure Lit where
  var : ℕ
  neg : Bool

/-- A 3-CNF formula: a list of clauses, each exactly three literals. Variables are natural-number
indices (no separate declared number of variables). -/
abbrev Formula := List (Lit × Lit × Lit)

/-- Value of a literal under an assignment. -/
def Lit.eval (a : ℕ → Bool) (l : Lit) : Bool := xor (a l.var) l.neg

/-- Satisfiability of a formula. -/
def Satisfiable (φ : Formula) : Prop :=
  ∃ a : ℕ → Bool, ∀ c ∈ φ, (c.1.eval a || c.2.1.eval a || c.2.2.eval a) = true

/-- Self-delimiting binary encoding of a natural number: length in unary, a separator, then the
binary digits (least significant first). Its length is `2 * Nat.size m + 1`. -/
def encNat (m : ℕ) : List Bool := List.replicate (Nat.size m) true ++ false :: Nat.bits m

def encLit (l : Lit) : List Bool := encNat l.var ++ [l.neg]

/-- Encoding of a formula: each clause is `true` followed by its three literals, then a final
`false`. The ordinary binary encoding length of `φ` is `(encodeFormula φ).length`. -/
def encodeFormula (φ : Formula) : List Bool :=
  (φ.flatMap fun c => true :: (encLit c.1 ++ encLit c.2.1 ++ encLit c.2.2)) ++ [false]

/-! ## Graphs as explicit outputs -/

/-- A nonempty finite simple undirected unweighted graph given by its adjacency matrix. -/
structure NGraph where
  n : ℕ
  n_pos : 0 < n
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  irrefl : ∀ i, adj i i = false

namespace NGraph

/-- The Mathlib simple graph on `Fin n`. -/
def toSimpleGraph (G : NGraph) : SimpleGraph (Fin G.n) where
  Adj i j := G.adj i j = true
  symm := ⟨fun i j h => by simpa [G.symm j i] using h⟩
  loopless := ⟨fun i h => by simp [G.irrefl i] at h⟩

/-- Explicit output: `n` in binary (self-delimiting) then the `n × n` adjacency matrix row by row. -/
def encode (G : NGraph) : List Bool :=
  encNat G.n ++ (List.ofFn fun i : Fin G.n => List.ofFn fun j : Fin G.n => G.adj i j).flatten

/-- Three-colorability. -/
def ThreeColorable (G : NGraph) : Prop := G.toSimpleGraph.Colorable 3

/-- `α(G)`, the independence number (Mathlib's `indepNum`; for a finite graph the underlying
`sSup` is over a nonempty bounded set of naturals, so no junk). -/
noncomputable def alpha (G : NGraph) : ℕ := G.toSimpleGraph.indepNum

end NGraph

/-! ## Model of computation

Mathlib's `Turing.TM2ComputableInPolyTime ea eb f`: a (finite, multi-stack) TM2 machine computes
`f`, with inputs written as the word `ea a` and the output word `eb (f a)`, in at most
`time.eval (ea a).length` steps for a polynomial `time : Polynomial ℕ`. It is a `Type`, so we use
`Nonempty`. -/

/-- Polynomial-time computable functions on words (input `id`, output `id`). -/
def PolyTimeFun (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)

/-- Polynomial-time decidable languages (output `[true]` / `[false]`). -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f) ∧
    ∀ x, x ∈ L ↔ f x = true

/-- Pairing of an instance `x` with a witness `w`: `x` is length-prefixed. -/
def pairEnc (x w : List Bool) : List Bool := encNat x.length ++ x ++ w

/-- NP: there are a polynomial `p` and a polynomial-time verifier `ver` with
`x ∈ L ↔ ∃ w, |w| ≤ p(|x|) ∧ ver(x, w) = true`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (ver : List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) ver) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ ver (pairEnc x w) = true

/-- NP-hardness of a promise problem `(Yes, No)`: every language in NP has a polynomial-time
many-one (Karp) reduction mapping members to `Yes` and non-members to `No`. -/
def PromiseNPHard (Yes No : Set (List Bool)) : Prop :=
  ∀ L : Set (List Bool), InNP L → ∃ f : List Bool → List Bool, PolyTimeFun f ∧
    ∀ x, (x ∈ L → f x ∈ Yes) ∧ (x ∉ L → f x ∈ No)

/-- Encoded three-colorable graphs. -/
def YesSet : Set (List Bool) := {s | ∃ G : NGraph, s = G.encode ∧ G.ThreeColorable}

/-- Encoded graphs where every independent set has fewer than `δ n` vertices. -/
def NoSet (δ : ℝ) : Set (List Bool) := {s | ∃ G : NGraph, s = G.encode ∧ (G.alpha : ℝ) < δ * G.n}

/-- Theorem 1.1: for every fixed `0 < δ < 1/3` a polynomial-time map `R_δ` from formulas to
graphs (explicit encoded output) with the two implications; the output size is polynomial in the
encoding length (stated explicitly as well, although a consequence of the time bound). -/
theorem reading_main (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    ∃ R : Formula → NGraph,
      Nonempty (Turing.TM2ComputableInPolyTime encodeFormula NGraph.encode R) ∧
      (∃ p : Polynomial ℕ, ∀ φ : Formula,
        (R φ).encode.length ≤ p.eval (encodeFormula φ).length) ∧
      ∀ φ : Formula,
        (Satisfiable φ → (R φ).ThreeColorable) ∧
        (¬ Satisfiable φ → ((R φ).alpha : ℝ) < δ * (R φ).n) := sorry

/-- Abstract, first consequence: distinguishing three-colorable graphs from graphs with
independence ratio below `δ` is NP-hard (promise problem, Karp reductions from all of NP). -/
theorem reading_abstract_distinguish (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    PromiseNPHard YesSet (NoSet δ) := sorry

/-- Encoding of a `c`-coloring of the vertices of a graph: concatenated encodings of colors. -/
def encodeColoring {n c : ℕ} (col : Fin n → Fin c) : List Bool :=
  (List.ofFn fun v => encNat (col v : ℕ)).flatten

/-- Abstract, second consequence: for fixed `c ≥ 3`, finding a proper `c`-coloring of a
three-colorable graph is NP-hard, rendered as: a polynomial-time algorithm that on every encoded
three-colorable graph outputs (the encoding of) a proper `c`-coloring would put all of NP in P. -/
theorem reading_abstract_coloring (c : ℕ) (hc : 3 ≤ c) :
    ∀ A : List Bool → List Bool, PolyTimeFun A →
      (∀ G : NGraph, G.ThreeColorable →
        ∃ col : Fin G.n → Fin c,
          (∀ u v, G.toSimpleGraph.Adj u v → col u ≠ col v) ∧ A G.encode = encodeColoring col) →
      ∀ L : Set (List Bool), InNP L → InP L := sorry

/-
AMBIGUITIES AND CHOICES.
* Model of computation: Mathlib's `Turing.TM2ComputableInPolyTime ea eb f` (the TM2 model with a
  polynomial `time : Polynomial ℕ`; number of steps at most `time.eval (length of ea a)`), used
  with `ea = encodeFormula` and `eb = NGraph.encode` directly, so "running time polynomial in the
  encoding length" is literally the structure's time bound, with the input length = binary
  encoding length. The structure is `Type`-valued, hence `Nonempty`. The constants and degree
  may depend on `δ` because `∃ R` is after `∀ δ` and the polynomial is inside. "Output size
  polynomial": added as a separate conjunct.
* The encoding of formulas is mine (self-delimiting binary variable indices); any reasonable
  encoding is polynomially related, but the statement is for this one. Formulas have exactly three
  literals per clause, repeated literals/variables allowed, variables are naturals.
* Graphs: `NGraph` (adjacency matrix with symmetry, no loops, n ≥ 1) is "nonempty finite simple
  undirected unweighted"; output explicit as `n` in self-delimiting binary then `n²` bits.
  α(G) is `SimpleGraph.indepNum` (finite graph: no junk); 3-colorable is `Colorable 3`
  (colorings are of all vertices). The comparison `α < δ n` is in ℝ.
* Satisfiable / unsatisfiable on all formulas including empty (empty formula satisfiable).
* NP-hardness: `InNP` defined via polynomial-time verifier with polynomial-length witness (pair
  encoding length-prefixed), `PromiseNPHard` = every NP language Karp-reduces (poly-time,
  many-one) into the promise problem (Yes -> Yes, No -> No). Mathlib has no NP/P/reductions. Equivalent to
  reducing 3-SAT (Cook-Levin) but not stated that way.
* c-coloring consequence: "finding a proper c-coloring of a three-colorable graph is NP-hard" is a
  search promise problem; I render it as "any poly-time algorithm solving it puts NP in P",
  i.e. P = NP conditional on solvability. A genuine Turing (oracle) reduction statement would be
  stronger and Mathlib has no oracle machines. A has arbitrary behaviour on non-encodings and on
  non-3-colorable graphs.
* Output coloring format: concatenated self-delimiting binary colors in vertex order.
* `0 < δ < 1/3` real, no decimals; `1 / 3` is a real division of literals, not junk.
-/

end ReaderB
