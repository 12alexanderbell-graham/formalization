import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading A of O105: hardness of coloring three-colorable graphs

Source: `indepsets/sources/excerpts.tex` (abstract and Theorem 1.1 of the introduction).

Model of computation: Mathlib's `Turing.TM2ComputableInPolyTime` (deterministic multi-stack
Turing machines with finitely many stacks, labels and local states, over finite alphabets),
with inputs and outputs given as binary strings `List Bool` encoded by the identity. Running
time is the number of machine steps, bounded by a polynomial `Polynomial ℕ` evaluated at the
input length. Output size is additionally bounded by an explicit polynomial.

Encodings: formulas are encoded by an explicit binary encoding `encodeFormula` (variable indices
written in binary); graphs on `Fin n` are output as their adjacency matrix, row by row (`n * n`
bits); colorings `Fin n → Fin c` are written one-hot (`n * c` bits).

NP-hardness: Mathlib has no classes P or NP. NP is defined here by polynomial-time verifiers with
polynomially bounded witnesses. NP-hardness of the promise (distinguishing) problem is rendered as
a polynomial-time many-one reduction from every NP language; NP-hardness of the search problem
"find a proper `c`-coloring of a three-colorable graph" is rendered as a polynomial-time
reduction with one oracle call that works for every correct solver of the search problem.
-/

namespace ReaderA

/-! ## Boolean 3-CNF formulas and their binary encoding -/

/-- A literal: a variable index together with its sign (`pos = true` for `x_var`,
`pos = false` for `¬ x_var`). -/
structure Literal where
  var : ℕ
  pos : Bool

/-- A clause of a 3-CNF formula: a disjunction of at most three literals. -/
structure Clause where
  lits : List Literal
  length_le : lits.length ≤ 3

/-- A Boolean 3-CNF formula: a conjunction (list) of clauses. -/
abbrev Formula := List Clause

/-- `φ` is satisfiable: some truth assignment makes some literal of every clause true. -/
def Satisfiable (φ : Formula) : Prop :=
  ∃ σ : ℕ → Bool, ∀ C ∈ φ, ∃ l ∈ C.lits, σ l.var = l.pos

/-- Two-bit codes for the four symbols `0`, `1`, end-of-literal, end-of-clause. -/
def symZero : List Bool := [false, false]
def symOne : List Bool := [false, true]
def symLitEnd : List Bool := [true, false]
def symClauseEnd : List Bool := [true, true]

/-- A bit as a symbol. -/
def encBit (b : Bool) : List Bool := if b then symOne else symZero

/-- Literal: sign bit, then the variable index in binary (`Nat.bits`, least significant bit
first), then end-of-literal. -/
def encodeLiteral (l : Literal) : List Bool :=
  encBit l.pos ++ (Nat.bits l.var).flatMap encBit ++ symLitEnd

/-- Clause: its literals, then end-of-clause. -/
def encodeClause (C : Clause) : List Bool :=
  C.lits.flatMap encodeLiteral ++ symClauseEnd

/-- The ordinary binary encoding of a formula; its length is the encoding length. -/
def encodeFormula (φ : Formula) : List Bool :=
  φ.flatMap encodeClause

/-! ## Graphs, colorings and their encodings -/

open Classical in
/-- Explicit output of a finite simple graph on `Fin n`: its adjacency matrix, row by row. -/
noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => decide (G.Adj i j)

/-- Explicit output of a map `Fin n → Fin c`: for each vertex, the one-hot vector of its color. -/
def encodeColoring {n c : ℕ} (col : Fin n → Fin c) : List Bool :=
  (List.finRange n).flatMap fun v => (List.finRange c).map fun j => decide (col v = j)

/-- A proper coloring: adjacent vertices get different colors (every vertex is colored). -/
def IsProperColoring {n c : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Fin c) : Prop :=
  ∀ u v, G.Adj u v → col u ≠ col v

/-! ## Polynomial time and NP -/

/-- Deterministic polynomial-time computable function on binary strings (Mathlib's TM2 model). -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) f)

/-- Deterministic polynomial-time computable predicate on binary strings (output one bit). -/
def PolyTimeBool (g : List Bool → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (fun b : Bool => [b]) g)

/-- Encoding of a pair of binary strings as one binary string (self-delimiting first part). -/
def pairEncode (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- NP: languages with a polynomial-time verifier and polynomially bounded witnesses. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ V : List Bool → Bool, PolyTimeBool V ∧ ∃ q : Polynomial ℕ,
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (pairEncode x w) = true

/-! ## Claims -/

/-- Introduction: every three-colorable nonempty finite graph has an independent set of size at
least `n / 3`. -/
theorem reading_intro_color_class (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : G.Colorable 3) : (n : ℝ) / 3 ≤ (G.indepNum : ℝ) := sorry

/-- Theorem 1.1: for every fixed real `0 < δ < 1/3` there is a deterministic polynomial-time
algorithm `R_δ` mapping each explicitly encoded 3-CNF formula `φ` to (the adjacency matrix of)
a nonempty finite simple graph `G_φ` such that satisfiable `φ` gives a three-colorable `G_φ`
and unsatisfiable `φ` gives `α(G_φ) < δ |V(G_φ)|`; running time and output size are polynomial
in the binary encoding length of `φ`, with polynomials depending only on `δ`. -/
theorem reading_thm_main (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    ∃ Rδ : List Bool → List Bool, PolyTime Rδ ∧
      (∃ q : Polynomial ℕ, ∀ φ : Formula,
        (Rδ (encodeFormula φ)).length ≤ q.eval (encodeFormula φ).length) ∧
      ∀ φ : Formula, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        0 < n ∧ Rδ (encodeFormula φ) = encodeGraph G ∧
        (Satisfiable φ → G.Colorable 3) ∧
        (¬ Satisfiable φ → (G.indepNum : ℝ) < δ * n) := sorry

/-- Abstract, first consequence: for every fixed `0 < δ < 1/3` it is NP-hard to distinguish
three-colorable graphs from graphs in which every independent set has fewer than `δ n`
vertices: every NP language reduces in polynomial time to this promise problem. -/
theorem reading_abstract_distinguish_np_hard (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTime f ∧ ∀ x : List Bool,
        (x ∈ L → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          0 < n ∧ f x = encodeGraph G ∧ G.Colorable 3) ∧
        (x ∉ L → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          0 < n ∧ f x = encodeGraph G ∧
          ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → (s.card : ℝ) < δ * n) := sorry

/-- Abstract, second consequence: for every fixed integer `c ≥ 3`, finding a proper `c`-coloring
of a three-colorable graph is NP-hard: every NP language is decided by a polynomial-time
procedure that makes one call to any solver `A` of the search problem (`A` returns, on the
encoding of any nonempty three-colorable graph, the encoding of a proper `c`-coloring of it, and
is arbitrary on other inputs). -/
theorem reading_abstract_coloring_np_hard (c : ℕ) (hc : 3 ≤ c) :
    ∀ L : Set (List Bool), InNP L →
      ∃ (f : List Bool → List Bool) (g : List Bool → Bool), PolyTime f ∧ PolyTimeBool g ∧
        ∀ A : List Bool → List Bool,
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → G.Colorable 3 →
            ∃ col : Fin n → Fin c, IsProperColoring G col ∧ A (encodeGraph G) = encodeColoring col) →
          ∀ x : List Bool, x ∈ L ↔ g (pairEncode x (A (f x))) = true := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

1. Model of computation: Mathlib's `Turing.TM2ComputableInPolyTime ea eb f` (in
   `Mathlib/Computability/TuringMachine/Computable.lean`): a finite TM2 machine (finitely many
   stacks, finite alphabets, finitely many labels and local states; deterministic step function)
   which on input `ea a` halts with `eb (f a)` on its output stack within
   `time.eval (ea a).length` steps, `time : Polynomial ℕ`. It is a `Type`-valued structure, so
   "is polynomial-time" is `Nonempty (…)`. Inputs and outputs are binary strings (`ea = eb = id`
   on `List Bool`; for a Boolean output `eb b = [b]`). The algorithm must halt in polynomial
   time on every binary string, not only on encodings of formulas; on non-encodings its output is
   unconstrained. This is the standard convention and is no stronger in substance (malformed
   inputs can be detected in polynomial time).
2. "Running time and explicit output size are polynomial in the ordinary binary encoding length":
   time is the TM2 step bound in terms of the input length; output size is stated separately as
   `(R_δ (encodeFormula φ)).length ≤ q.eval (encodeFormula φ).length`. Since the existential over
   `R_δ`, the time polynomial and `q` is inside `∀ δ` and outside `∀ φ`, constants and degree may
   depend on `δ` but not on `φ`.
3. 3-CNF: clauses with at most three literals (some texts require exactly three; padding makes
   the two classes polynomially equivalent, and "at most" gives the stronger theorem). Variables
   are natural numbers; the empty formula and repeated literals are allowed.
4. "Ordinary binary encoding": `encodeFormula` writes each literal as a sign bit, the variable
   index in binary, and a separator, and each clause as its literals plus a separator; every
   symbol is two bits. Its length is within a constant factor of any reasonable binary encoding
   (with variable indices in binary), so polynomial bounds do not depend on this choice. A
   different encoding (e.g. a header with the number of variables) is polynomially equivalent.
5. Output graph: "nonempty finite simple undirected unweighted graph" is `G : SimpleGraph (Fin n)`
   with `0 < n` (Mathlib's `SimpleGraph` is undirected, loopless, unweighted). The explicit
   output is required to be exactly the adjacency-matrix encoding `encodeGraph G` (row-major,
   `n * n` bits), which determines `n` and `G`. Vertex labels `Fin n` are part of the output.
6. Three-colorable: Mathlib's `G.Colorable 3` (a total map to `Fin 3` that is proper), matching
   "covers every vertex". "Not supplied with the graph": the output is only `encodeGraph G`.
7. `α(G)`: Mathlib's `SimpleGraph.indepNum`, defined by `sSup` over sizes of independent sets.
   On `Fin n` that set of sizes is nonempty (contains `0`) and bounded by `n`, so the `sSup` is
   the genuine maximum; no junk. In the abstract-level theorem I state "every independent set has
   fewer than `δ n` vertices" directly with `IsIndepSet` and `Finset.card`, which is equivalent.
8. Comparisons `α < δ |V|` and `n / 3 ≤ α` are in `ℝ` (casts of naturals), avoiding ℕ division.
9. NP: defined by verifiers, `InNP L` iff there are a polynomial-time Boolean verifier and a
   polynomial `q` with `x ∈ L ↔ ∃ w, |w| ≤ q(|x|) ∧ V(x, w)`; pairs are encoded by
   `pairEncode` (bits of `x` doubled with a `1` prefix, then `00`, then `w`). Languages are sets
   of binary strings.
10. NP-hardness of the distinguishing (promise) problem: every NP language `L` has a
   polynomial-time map `f` sending members to encodings of nonempty three-colorable graphs and
   non-members to encodings of nonempty graphs all of whose independent sets have fewer than
   `δ n` vertices (Karp reduction to a promise problem). Theorem 1.1 together with the
   Cook–Levin theorem (not in Mathlib) gives it. The graphs are nonempty, as in Theorem 1.1.
11. NP-hardness of the search problem: rendered as a one-query polynomial-time Turing reduction
   that is correct for every solver `A` of the search problem (no assumption on `A`'s running
   time or on its outputs for non-three-colorable inputs): polynomial-time `f` (query) and `g`
   (decision from `x` and the answer). `g`'s time is polynomial in the length of its whole input,
   which includes the oracle answer. This is stronger than "a polynomial-time algorithm for the
   search problem would give P = NP", which it implies. The colors are `Fin c`; the answer
   encoding is one-hot.
12. The fixed `δ` is a real number with `0 < δ < 1/3` (written `1 / 3` in `ℝ`); `c` is a natural
   number with `c ≥ 3`.
13. The introduction sentence that a three-colorable graph has an independent set of size at
   least `n / 3` is included as a separate (elementary) reading theorem.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

-- Reading C, target O, family `indepsets` (O105). Written from the excerpt only.
-- Choices and ambiguities are listed in the comment block at the end of the file.

namespace ReaderC

/-- A literal: a variable index (a natural number) and a sign; true is the positive literal. -/
abbrev Lit := ℕ × Bool

/-- An explicitly given Boolean 3-CNF formula: nvars variables with indices below nvars,
and a list of clauses, each clause a list of exactly three literals (repetitions allowed). -/
structure CNF3 where
  nvars : ℕ
  clauses : List (List Lit)
  clause_len : ∀ c ∈ clauses, c.length = 3
  var_lt : ∀ c ∈ clauses, ∀ l ∈ c, l.1 < nvars

/-- The value of a literal under an assignment sigma (only the variables below nvars matter). -/
def evalLit (σ : ℕ → Bool) (l : Lit) : Bool :=
  if l.2 then σ l.1 else !σ l.1

/-- Satisfiability: some assignment makes every clause contain a true literal. -/
def Satisfiable (φ : CNF3) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ.clauses, ∃ l ∈ c, evalLit σ l = true

/-- A nonempty finite simple graph, given explicitly by its adjacency matrix on Fin n. -/
structure Graph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  n_pos : 0 < n
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

/-- G has a proper k-coloring: a map c from vertices to colors in Fin k such that
adjacent vertices get different colors. Three-colorable is Colorable 3. -/
def Graph.Colorable (G : Graph) (k : ℕ) : Prop :=
  ∃ c : Fin G.n → Fin k, ∀ i j, G.adj i j = true → c i ≠ c j

/-- S is an independent set: no two of its vertices are adjacent. -/
def Graph.IndepSet (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, G.adj i j = false

/-- a is alpha(G): the maximum size of an independent set, as a predicate
(some independent set of size a exists, and every independent set has size at most a).
This avoids the junk of sup over an empty set. -/
def Graph.IsAlpha (G : Graph) (a : ℕ) : Prop :=
  (∃ S : Finset (Fin G.n), G.IndepSet S ∧ S.card = a) ∧
    ∀ S : Finset (Fin G.n), G.IndepSet S → S.card ≤ a

/-- Self-delimiting binary code of a natural number n: the Elias gamma code of n + 1.
The length of the code of n is 2 * (bit length of n + 1) - 1. The subtraction is of a
positive number (the digit list is nonempty), so it is not a junk case. -/
def encNat (n : ℕ) : List Bool :=
  List.replicate ((Nat.toDigits 2 (n + 1)).length - 1) false ++
    (Nat.toDigits 2 (n + 1)).map (fun c => decide (c = '1'))

/-- Binary encoding of a 3-CNF formula: nvars, the number of clauses, then each literal as its
variable index followed by its sign bit. Clauses have fixed length three, so no separators
are needed; the code is injective. -/
def encCNF (φ : CNF3) : List Bool :=
  encNat φ.nvars ++ encNat φ.clauses.length ++
    φ.clauses.flatMap (fun c => c.flatMap (fun l => encNat l.1 ++ [l.2]))

/-- Binary encoding of an output graph: its size n, then the n-by-n adjacency matrix row by row.
The code is injective and its length is polynomial in n, so the output size is explicit. -/
def encGraph (G : Graph) : List Bool :=
  encNat G.n ++ (List.finRange G.n).flatMap (fun i => (List.finRange G.n).map (fun j => G.adj i j))

-- Model of computation: Mathlib's Turing.TM2ComputableInPolyTime. A machine (TM2, with
-- binary input and output alphabets) on input encCNF phi halts after at most
-- time.eval (length (encCNF phi)) steps with output encGraph (f phi), where time is a
-- polynomial in the binary encoding length. The output length is bounded by the running time.
-- Deterministic polynomial time with the explicit encodings above is the statement below.

-- Theorem 1.1 (for every fixed 0 < delta < 1/3): gap reduction from 3-CNF SAT.
theorem reading_theorem_gap_reduction :
    ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 3 →
      ∃ f : CNF3 → Graph, Nonempty (Turing.TM2ComputableInPolyTime encCNF encGraph f) ∧
        ∀ φ : CNF3,
          (Satisfiable φ → (f φ).Colorable 3) ∧
          (¬ Satisfiable φ → ∀ a : ℕ, (f φ).IsAlpha a → (a : ℝ) < δ * ((f φ).n : ℝ)) := sorry

-- First consequence: NP-hardness of the distinguishing problem. Rendered as a polynomial-time
-- reduction from 3-CNF SAT (NP-complete by the Cook-Levin theorem, not in Mathlib) to the
-- distinguishing problem: satisfiable exactly when the output is three-colorable, and in
-- the unsatisfiable case the output has small independence number.
theorem reading_consequence_distinguishing_np_hard :
    ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 3 →
      ∃ f : CNF3 → Graph, Nonempty (Turing.TM2ComputableInPolyTime encCNF encGraph f) ∧
        ∀ φ : CNF3,
          (Satisfiable φ ↔ (f φ).Colorable 3) ∧
          (¬ Satisfiable φ → ∀ a : ℕ, (f φ).IsAlpha a → (a : ℝ) < δ * ((f φ).n : ℝ)) := sorry

-- Second consequence: for every fixed c >= 3, finding a proper c-coloring of a three-colorable
-- graph is NP-hard. Rendered as a polynomial-time reduction from 3-CNF SAT such that the
-- output is three-colorable whenever phi is satisfiable (the promise), and phi is satisfiable
-- exactly when the output is c-colorable. A polynomial-time algorithm that returns a proper
-- c-coloring of any promised graph, with a polynomial check of the returned coloring, would
-- decide 3-CNF SAT through this reduction.
theorem reading_consequence_c_coloring_np_hard :
    ∀ c : ℕ, 3 ≤ c →
      ∃ f : CNF3 → Graph, Nonempty (Turing.TM2ComputableInPolyTime encCNF encGraph f) ∧
        ∀ φ : CNF3,
          (Satisfiable φ → (f φ).Colorable 3) ∧
          (Satisfiable φ ↔ (f φ).Colorable c) := sorry

/-
Ambiguities and choices (reading C, O105):
1. Formulas: CNF3 has clauses that are lists of exactly three literals (repetitions allowed),
   variables are natural numbers below nvars, and literals carry a sign Bool. "3-CNF" with at
   most three literals would be polynomially equivalent after padding.
2. Satisfiability: exists sigma : ℕ -> Bool such that each clause has a true literal.
3. Graphs: nonempty (n_pos), simple (symm, loopless), output explicit as an adjacency matrix
   Fin n -> Fin n -> Bool. Vertices are Fin n, so the output size is n^2 bits plus the code of n.
4. Three-colorability: Colorable 3 is a total map Fin n -> Fin 3 with adjacent vertices colored
   differently. It covers every vertex. c-coloring is Colorable c.
5. alpha(G): IsAlpha is a predicate (max size of an independent set, existence and bound),
   so no sup over an empty set or junk value appears.
6. Binary encoding: encNat is Elias gamma on n + 1 (self-delimiting, so injective), encCNF and
   encGraph concatenate these codes. Their lengths are the "ordinary binary encoding lengths"
   up to polynomial factors; any standard encoding is polynomially related.
7. Model of computation: Mathlib's Turing.TM2ComputableInPolyTime with encodings ea = encCNF
   and eb = encGraph over the Bool alphabet. Its time bound is a Polynomial evaluated at the
   length of the encoding of the input, which is the stated polynomial-time requirement.
   Deterministic, since TM2 machines are deterministic.
8. Theorem 1.1: the excerpt states "for every fixed 0 < delta < 1/3"; delta is quantified
   before f, so the reduction may depend on delta but not on phi. The coloring in the first
   implication is total (Colorable covers all of Fin n).
9. NP-hardness rendering: NP is not in Mathlib. NP-hardness is rendered as a polynomial-time
   reduction from 3-CNF SAT (NP-complete by Cook-Levin, cited, not formalized). The first
   consequence is therefore a Karp-type reduction to the promise problem: satisfiable iff the
   output is three-colorable, with the small-alpha side on the unsatisfiable inputs.
   The consequence as printed is essentially Theorem 1.1 plus the iff, which follows since an
   unsatisfiable output has alpha < delta n < n/3 and so is not three-colorable.
10. The c-coloring consequence is rendered as a reduction from 3-CNF SAT that keeps the
    promise (satisfiable implies three-colorable) and is an iff for c-colorability. The
    construction for c >= 3 takes delta = 1/(c+1) in Theorem 1.1, which gives alpha < n/c and
    so no proper c-coloring on the unsatisfiable side. That derivation is not formalized here.
11. Not formalized: the polynomial degree and constants depend on delta but not phi, which is
    implicit in the order of quantifiers (delta before f).
-/

end ReaderC

end WrapC
