import Mathlib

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
