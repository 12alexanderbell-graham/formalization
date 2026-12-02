import Mathlib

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
