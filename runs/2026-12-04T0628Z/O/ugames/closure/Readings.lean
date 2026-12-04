import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


/-!
# Blind reading A of the five excerpts on Unique Games and optimal approximation thresholds

Every definition below is written from the excerpts `ugt.tex`, `maxcut.tex`, `vertexcover.tex`,
`minuncut.tex`, `dfvs.tex`. The machine model is Mathlib's bundled stack machine `FinTM2`,
used through `Turing.TM2ComputableInPolyTime`, with the extra requirement that every stack
alphabet is finite. All encodings are concrete binary functions defined here. The reading
theorems are stated with `sorry`; the comment block at the end of the file records every
ambiguity and the choice made.
-/

namespace ReaderA

open Turing

/-! ## Machine model -/

/-- `f` is computed by a deterministic multi-stack Turing machine (`FinTM2`) in time bounded by a
polynomial in the length of the input encoding, every stack alphabet of that machine being finite
(Mathlib only asks finiteness of the input alphabet). -/
def PolyTime {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) : Prop :=
  ∃ h : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (h.tm.Γ k)

/-! ## Concrete binary encodings (self-delimiting) -/

def encBool (b : Bool) : List Bool := [b]

/-- binary digits (least significant first) each flagged by `true`, terminated by `false` -/
def encNat (n : ℕ) : List Bool := (n.bits.flatMap fun b => [true, b]) ++ [false]

/-- each item flagged by `true`, the list terminated by `false` -/
def encList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  (l.flatMap fun a => true :: e a) ++ [false]

def encInt (z : ℤ) : List Bool := encBool (decide (z < 0)) ++ encNat z.natAbs

/-- binary numerator and binary denominator -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- an input word followed by a certificate -/
def encBoolPair (p : List Bool × List Bool) : List Bool := encList encBool p.1 ++ p.2

/-! ## P and NP (languages over `Bool`) -/

def InP (L : Set (List Bool)) : Prop :=
  ∃ d : List Bool → Bool, PolyTime id encBool d ∧ ∀ w, w ∈ L ↔ d w = true

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), PolyTime encBoolPair encBool V ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ V (x, c) = true

def ClassP : Set (Set (List Bool)) := {L | InP L}

def ClassNP : Set (Set (List Bool)) := {L | InNP L}

/-- `P = NP` -/
def PEqNP : Prop := ClassP = ClassNP

/-! ## 3SAT -/

/-- a literal: a variable (a natural number) and a negation flag -/
structure Lit where
  var : ℕ
  neg : Bool

def Lit.eval (a : ℕ → Bool) (l : Lit) : Bool := if l.neg then !a l.var else a l.var

/-- a clause with exactly three literals (repetitions allowed) -/
abbrev Clause3 := Lit × Lit × Lit

/-- a 3CNF formula: a list of clauses -/
abbrev Formula3 := List Clause3

def clause3Sat (a : ℕ → Bool) (c : Clause3) : Prop :=
  c.1.eval a = true ∨ c.2.1.eval a = true ∨ c.2.2.eval a = true

def Satisfiable3 (φ : Formula3) : Prop := ∃ a : ℕ → Bool, ∀ c ∈ φ, clause3Sat a c

def encLit (l : Lit) : List Bool := encNat l.var ++ encBool l.neg

def encClause3 (c : Clause3) : List Bool := encLit c.1 ++ encLit c.2.1 ++ encLit c.2.2

def encFormula3 : Formula3 → List Bool := encList encClause3

/-- the 3SAT language: words that encode a satisfiable formula -/
def ThreeSAT : Set (List Bool) := {w | ∃ φ : Formula3, encFormula3 φ = w ∧ Satisfiable3 φ}

/-! ## Unique Games (`ugt.tex`) -/

/-- A Unique Games instance: vertices `Fin n`, alphabet `K`, a nonempty list of oriented
constraints `(u, v, π)` with `π` a permutation of `K`. -/
structure UGInst (K : Type) where
  n : ℕ
  cons : List (Fin n × Fin n × Equiv.Perm K)
  cons_ne_nil : cons ≠ []

namespace UGInst

variable {K : Type}

/-- fraction of the constraint list satisfied by the labeling `a`
(`a` satisfies `(u, v, π)` when `a v = π (a u)`); the list is nonempty -/
def value [DecidableEq K] (G : UGInst K) (a : Fin G.n → K) : ℚ :=
  ((G.cons.countP fun e => decide (a e.2.1 = e.2.2 (a e.1)) : ℕ) : ℚ) / (G.cons.length : ℚ)

/-- `val G`: the maximum value over the finitely many (and at least one) labelings -/
def val [Fintype K] [DecidableEq K] [Nonempty K] (G : UGInst K) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty G.value

/-- at most one constraint on each unordered pair of vertices -/
def IsSimple (G : UGInst K) : Prop := (G.cons.map fun e => Sym2.mk (e.1, e.2.1)).Nodup

/-- two disjoint vertex sets (`side = false`, `side = true`), every constraint between them -/
def IsBipartite (G : UGInst K) : Prop :=
  ∃ side : Fin G.n → Bool, ∀ e ∈ G.cons, side e.1 ≠ side e.2.1

/-- every constraint is a translation `a(v) = a(u) + c` -/
def IsTranslation [Add K] (G : UGInst K) : Prop :=
  ∀ e ∈ G.cons, ∃ c : K, ∀ x : K, e.2.2 x = x + c

/-- explicit encoding: vertex count, then each constraint as its two endpoints and the full
table of its permutation (images of the alphabet listed in the order `enumK`) -/
def enc (enumK : List K) (encK : K → List Bool) (G : UGInst K) : List Bool :=
  encNat G.n ++
    encList (fun e => encNat e.1.val ++ encNat e.2.1.val ++ encList encK (enumK.map e.2.2)) G.cons

end UGInst

/-- the alphabet `𝔽₂^s` -/
abbrev F2Vec (s : ℕ) := Fin s → ZMod 2

/-- the vector whose `i`-th coordinate is bit `i` of `m` -/
def F2Vec.ofNat (s m : ℕ) : F2Vec s := fun i => if m.testBit i.val then 1 else 0

/-- all `2 ^ s` vectors, in the order of the integers they spell -/
def F2Vec.enum (s : ℕ) : List (F2Vec s) := (List.range (2 ^ s)).map (F2Vec.ofNat s)

def F2Vec.enc {s : ℕ} (v : F2Vec s) : List Bool := List.ofFn fun i => decide (v i = 1)

def encUGF2 (s : ℕ) (G : UGInst (F2Vec s)) : List Bool :=
  encNat s ++ UGInst.enc (F2Vec.enum s) F2Vec.enc G

def encUGFin (q : ℕ) (G : UGInst (Fin q)) : List Bool :=
  encNat q ++ UGInst.enc (List.finRange q) (fun x => encNat x.val) G

/-- Theorem thm:ugc (Unique Games Theorem). -/
theorem reading_ugc :
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      ∃ s : ℕ, 1 ≤ s ∧ ∃ f : Formula3 → UGInst (F2Vec s),
        PolyTime encFormula3 (encUGF2 s) f ∧
        ∀ φ : Formula3,
          (Satisfiable3 φ → 1 - ε ≤ ((f φ).val : ℝ)) ∧
          (¬ Satisfiable3 φ → ((f φ).val : ℝ) ≤ δ) ∧
          (f φ).IsSimple ∧ (f φ).IsBipartite ∧ (f φ).IsTranslation := sorry

/-- "Thus the result resolves the Unique Games Conjecture": the conjecture in its edge-value
formulation, as read from the excerpt (alphabet `Fin (q + 1)`, general permutations). -/
theorem reading_ugc_conjecture :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ q : ℕ, ∃ f : Formula3 → UGInst (Fin (q + 1)),
        PolyTime encFormula3 (encUGFin (q + 1)) f ∧
        ∀ φ : Formula3,
          (Satisfiable3 φ → 1 - ε ≤ ((f φ).val : ℝ)) ∧
          (¬ Satisfiable3 φ → ((f φ).val : ℝ) ≤ δ) := sorry

/-! ## Simple undirected graphs (Max-Cut, Vertex Cover, Min-UnCut) -/

/-- finite simple undirected unweighted graph: vertices `0, …, n - 1`, an explicit edge list
without loops and without two edges on the same unordered pair -/
structure SGraph where
  n : ℕ
  edges : List (ℕ × ℕ)
  valid : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  simple : (edges.map Sym2.mk).Nodup

def encSGraph (G : SGraph) : List Bool :=
  encNat G.n ++ encList (fun e => encNat e.1 ++ encNat e.2) G.edges

namespace SGraph

/-- number of edges crossing the bipartition `S`, complement -/
def cutSize (G : SGraph) (S : Finset ℕ) : ℕ :=
  G.edges.countP fun e => decide (e.1 ∈ S) != decide (e.2 ∈ S)

/-- maximum cut, over all subsets of the vertex set (the powerset is nonempty) -/
def maxCut (G : SGraph) : ℕ := (Finset.range G.n).powerset.sup G.cutSize

/-- the vertex set read off a sign list: vertex `v` is on the `true` side iff entry `v` is
`true` (entries beyond the list count as `false`, so every list is a cut) -/
def sideSet (G : SGraph) (l : List Bool) : Finset ℕ :=
  (Finset.range G.n).filter fun v => l.getD v false = true

def IsCover (G : SGraph) (S : Finset ℕ) : Prop := ∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S

open Classical in
/-- `τ(G)`, the minimum size of a vertex cover (the whole vertex set is one) -/
noncomputable def tau (G : SGraph) : ℕ :=
  Nat.find (⟨G.n, Finset.range G.n, subset_rfl, by simp,
      fun e he => Or.inl (Finset.mem_range.2 (G.valid e he).1)⟩ :
    ∃ k, ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ S.card ≤ k ∧ G.IsCover S)

/-- `Uncut_G(S)`: edges with both ends in `S` or both outside `S` -/
def uncut (G : SGraph) (S : Finset ℕ) : ℕ :=
  G.edges.countP fun e => decide (e.1 ∈ S) == decide (e.2 ∈ S)

open Classical in
/-- `OPT_uncut(G) = min_{S ⊆ V} Uncut_G(S)` (`S` and its complement may be empty) -/
noncomputable def optUncut (G : SGraph) : ℕ :=
  Nat.find (⟨G.edges.length, ∅, Finset.empty_subset _, List.countP_le_length⟩ :
    ∃ k, ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ G.uncut S ≤ k)

end SGraph

/-! ## Max-Cut (`maxcut.tex`) -/

/-- a graph with a rational probability distribution on its edge list (loops and repeated
edges allowed; weights nonnegative and summing to one) -/
structure WGraph where
  n : ℕ
  edges : List (ℕ × ℕ × ℚ)
  valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n
  nonneg : ∀ e ∈ edges, 0 ≤ e.2.2
  sum_one : (edges.map fun e => e.2.2).sum = 1

def encWGraph (G : WGraph) : List Bool :=
  encNat G.n ++ encList (fun e => encNat e.1 ++ encNat e.2.1 ++ encRat e.2.2) G.edges

def WGraph.cutWeight (G : WGraph) (S : Finset ℕ) : ℚ :=
  ((G.edges.filter fun e => decide (e.1 ∈ S) != decide (e.2.1 ∈ S)).map fun e => e.2.2).sum

/-- `Val(G)`: the maximum cut weight (maximum over the nonempty finite powerset) -/
def WGraph.Val (G : WGraph) : ℚ :=
  (Finset.range G.n).powerset.sup' (Finset.powerset_nonempty _) G.cutWeight

/-- the ratio of eq:gw-constant, used only for `-1 ≤ ρ < 1` -/
noncomputable def gwRatio (ρ : ℝ) : ℝ := 2 * Real.arccos ρ / (Real.pi * (1 - ρ))

/-- `α_GW`, the infimum (attained, see the comment block) of `gwRatio` on `[-1, 1)`; the set is
nonempty and bounded below by zero -/
noncomputable def alphaGW : ℝ := sInf (gwRatio '' Set.Ico (-1) 1)

/-- `B(t) = (2/π) arcsin t`, used for `0 < t < 1` -/
noncomputable def Bfun (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

/-- Theorem thm:main of `maxcut.tex`, in the meaning given right after it. -/
theorem reading_maxcut_main :
    ∀ α : ℝ, alphaGW < α → α ≤ 1 →
      (∃ A : SGraph → List Bool, PolyTime encSGraph (encList encBool) A ∧
        ∀ G : SGraph, α * (G.maxCut : ℝ) ≤ (G.cutSize (G.sideSet (A G)) : ℝ)) →
      PEqNP := sorry

/-- Theorem thm:gap of `maxcut.tex`, as a polynomial-time reduction from 3SAT. -/
theorem reading_maxcut_gap :
    ∀ t : ℚ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - Bfun t) / 4 →
      ∃ f : Formula3 → WGraph, PolyTime encFormula3 encWGraph f ∧
        ∀ φ : Formula3,
          (Satisfiable3 φ → (1 + (t : ℝ)) / 2 - ε ≤ ((f φ).Val : ℝ)) ∧
          (¬ Satisfiable3 φ → ((f φ).Val : ℝ) ≤ (1 + Bfun t) / 2 + ε) := sorry

/-! ## Vertex Cover (`vertexcover.tex`) -/

/-- Theorem thm:gap of `vertexcover.tex`. -/
theorem reading_vc_gap :
    ∀ m : ℕ, 4 ≤ m →
      ∃ f : Formula3 → SGraph, PolyTime encFormula3 encSGraph f ∧
        ∀ φ : Formula3,
          (Satisfiable3 φ → ((f φ).tau : ℚ) < (1 / 2 + 1 / (m : ℚ)) * (f φ).n) ∧
          (¬ Satisfiable3 φ → (1 - 1 / (m : ℚ)) * (f φ).n < ((f φ).tau : ℚ)) := sorry

/-- a deterministic polynomial-time `α`-approximation for Vertex Cover: on every graph it
returns an actual cover (a list of vertices) of size at most `α τ(G)` -/
def VCApprox (α : ℝ) : Prop :=
  ∃ A : SGraph → List ℕ, PolyTime encSGraph (encList encNat) A ∧
    ∀ G : SGraph, (∀ v ∈ A G, v < G.n) ∧ G.IsCover (A G).toFinset ∧
      ((A G).toFinset.card : ℝ) ≤ α * (G.tau : ℝ)

/-- Corollary thm:hardness, first sentence: approximating within `α` is NP-hard
(an `α`-approximation would put 3SAT in P). -/
theorem reading_vc_hardness :
    ∀ α : ℝ, 1 ≤ α → α < 2 → VCApprox α → InP ThreeSAT := sorry

/-- Corollary thm:hardness, second sentence (stated separately: it has its own quantifier and
conclusion `P = NP`). -/
theorem reading_vc_hardness_unless :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → VCApprox (2 - ε) → PEqNP := sorry

/-! ## Min-UnCut and minimum 2CNF clause deletion (`minuncut.tex`) -/

def encGraphK (p : SGraph × ℕ) : List Bool := encSGraph p.1 ++ encNat p.2

/-- Theorem thm:main of `minuncut.tex`. -/
theorem reading_minuncut_main :
    ∀ K : ℕ, 2 ≤ K →
      ∃ f : Formula3 → SGraph × ℕ, PolyTime encFormula3 encGraphK f ∧
        ∀ φ : Formula3, 1 ≤ (f φ).2 ∧
          (Satisfiable3 φ → (f φ).1.optUncut ≤ (f φ).2) ∧
          (¬ Satisfiable3 φ → K * (f φ).2 < (f φ).1.optUncut) := sorry

/-- a deterministic polynomial-time `C`-approximation for Min-UnCut: it returns a bipartition
(as a sign list) whose uncut cost is at most `C · OPT_uncut(G)` -/
def UncutApprox (C : ℝ) : Prop :=
  ∃ A : SGraph → List Bool, PolyTime encSGraph (encList encBool) A ∧
    ∀ G : SGraph, (G.uncut (G.sideSet (A G)) : ℝ) ≤ C * (G.optUncut : ℝ)

/-- The sentence after thm:main: for every real `C > 1`, a deterministic polynomial-time
`C`-approximation would imply `P = NP` (stated separately: it is a distinct claim). -/
theorem reading_minuncut_approx :
    ∀ C : ℝ, 1 < C → UncutApprox C → PEqNP := sorry

/-- a clause of exactly two literals -/
abbrev Clause2 := Lit × Lit

/-- an explicit list of two-literal disjunctions (clause occurrences) -/
abbrev Formula2 := List Clause2

def encFormula2 : Formula2 → List Bool := encList fun c => encLit c.1 ++ encLit c.2

/-- after deleting the clause occurrences with indices in `D`, the rest is satisfiable -/
def SatAfterDeletion (F : Formula2) (D : Finset ℕ) : Prop :=
  ∃ a : ℕ → Bool, ∀ (i : ℕ) (hi : i < F.length), i ∉ D →
    (F[i].1.eval a = true ∨ F[i].2.eval a = true)

open Classical in
/-- `OPT_del(F)`: fewest clause occurrences whose deletion leaves a satisfiable formula
(deleting all of them works) -/
noncomputable def optDel (F : Formula2) : ℕ :=
  Nat.find (⟨F.length, Finset.range F.length, subset_rfl, by simp,
      ⟨fun _ => false, fun i hi hD => absurd (Finset.mem_range.2 hi) hD⟩⟩ :
    ∃ k, ∃ D : Finset ℕ, D ⊆ Finset.range F.length ∧ D.card ≤ k ∧ SatAfterDeletion F D)

/-- a deterministic polynomial-time `C`-approximation: a feasible deletion set (indices of
occurrences) of size at most `C · OPT_del(F)`, on every formula -/
def DelApprox (C : ℝ) : Prop :=
  ∃ A : Formula2 → List ℕ, PolyTime encFormula2 (encList encNat) A ∧
    ∀ F : Formula2, (∀ i ∈ A F, i < F.length) ∧ SatAfterDeletion F (A F).toFinset ∧
      ((A F).toFinset.card : ℝ) ≤ C * (optDel F : ℝ)

/-- Corollary cor:min-2cnf-deletion: NP-hard within `C` (a `C`-approximation puts 3SAT in P),
and in particular a `C`-approximation would imply `P = NP`. -/
theorem reading_minuncut_2cnf :
    ∀ C : ℝ, 1 < C → (DelApprox C → InP ThreeSAT) ∧ (DelApprox C → PEqNP) := sorry

/-! ## Directed feedback vertex set (`dfvs.tex`) -/

/-- finite loopless digraph: vertices `0, …, n - 1`, an arc list without loops and without
repeated arcs; opposite arcs allowed -/
structure Digraph where
  n : ℕ
  arcs : List (ℕ × ℕ)
  valid : ∀ a ∈ arcs, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2
  nodup : arcs.Nodup

def encDigraph (G : Digraph) : List Bool :=
  encNat G.n ++ encList (fun a => encNat a.1 ++ encNat a.2) G.arcs

/-- `G - F` is acyclic: no directed closed walk of positive length avoids `F`
(equivalently, no directed cycle) -/
def Digraph.AcyclicAfter (G : Digraph) (F : Finset ℕ) : Prop :=
  ∀ v : ℕ, ¬ Relation.TransGen (fun u w => (u, w) ∈ G.arcs ∧ u ∉ F ∧ w ∉ F) v v

open Classical in
/-- `DFVS(G) = min {|F| : G - F acyclic}` (`F` the whole vertex set works) -/
noncomputable def Digraph.dfvs (G : Digraph) : ℕ :=
  Nat.find (⟨G.n, Finset.range G.n, subset_rfl, by simp, fun v h => by
      cases h with
      | single h => exact h.2.1 (Finset.mem_range.2 (G.valid _ h.1).1)
      | tail _ h => exact h.2.1 (Finset.mem_range.2 (G.valid _ h.1).1)⟩ :
    ∃ k, ∃ F : Finset ℕ, F ⊆ Finset.range G.n ∧ F.card ≤ k ∧ G.AcyclicAfter F)

def encDigraphK (p : Digraph × ℕ) : List Bool := encDigraph p.1 ++ encNat p.2

/-- Theorem thm:main of `dfvs.tex`: the gap problem is NP-hard, i.e. every NP language reduces
to it by a deterministic polynomial-time map on words. -/
theorem reading_dfvs_main :
    ∀ A : ℝ, 1 ≤ A → ∀ L ∈ ClassNP,
      ∃ g : List Bool → Digraph × ℕ, PolyTime id encDigraphK g ∧
        ∀ x : List Bool, 0 < (g x).2 ∧
          (x ∈ L → (g x).1.dfvs ≤ (g x).2) ∧
          (x ∉ L → A * ((g x).2 : ℝ) < ((g x).1.dfvs : ℝ)) := sorry

/-- a deterministic polynomial-time `A`-approximation for DFVS: on every digraph it returns a
directed feedback vertex set of size at most `A · DFVS(G)` -/
def DFVSApprox (A : ℝ) : Prop :=
  ∃ alg : Digraph → List ℕ, PolyTime encDigraph (encList encNat) alg ∧
    ∀ G : Digraph, (∀ v ∈ alg G, v < G.n) ∧ G.AcyclicAfter (alg G).toFinset ∧
      ((alg G).toFinset.card : ℝ) ≤ A * (G.dfvs : ℝ)

/-- "NP-hard to approximate within `A`", the "only if" direction of the sentence after
thm:main, stated as its own theorem. -/
theorem reading_dfvs_approx :
    ∀ A : ℝ, 1 ≤ A → DFVSApprox A → PEqNP := sorry

end ReaderA

/-
COMMENT BLOCK: ambiguities and choices (reader A).

Machine model.
* `PolyTime ea eb f` = there is `h : TM2ComputableInPolyTime ea eb f` (a `FinTM2` with input and
  output alphabets equivalent to `Bool`, outputting `eb (f a)` from `ea a` within
  `time.eval (ea a).length` steps, `time : Polynomial ℕ`) AND every stack alphabet `h.tm.Γ k`
  is finite. Mathlib's `FinTM2` only makes the input stack alphabet a `Fintype`; an "algorithm"
  works with a finite tape/stack alphabet, so I require all of them finite. (States, labels and
  the stack index set are already finite in `FinTM2`.) The machine is deterministic (`step` is a
  function), so "deterministic polynomial time" is this.
* Reductions from 3SAT are maps on formulas (structured objects `Formula3`), with input encoding
  `encFormula3`; the machine is constrained only on words that encode formulas, which is the
  usual meaning of a reduction from 3SAT (words encoding no formula are not instances; in the
  language `ThreeSAT` they are NO words, and a decider can recognise them in polynomial time).
  For DFVS the reduction is from an arbitrary NP language, so it is a map on all words
  (`ea = id`).
* Encodings: `encNat` is binary (LSB first) with each bit flagged by `true` and a final `false`,
  `encList` flags each item with `true` and ends with `false`, rationals are binary numerator
  (sign + magnitude) and binary denominator. All are self-delimiting, so injective on the
  structured objects (not proved here). Output lengths are polynomially related to the natural
  bit length, so "polynomial in the bit length" is preserved.
* P: languages `L ⊆ List Bool` decided by a polynomial-time machine computing `d : List Bool →
  Bool` (output encoded as one bit). NP: a polynomial `p` and a polynomial-time verifier `V` on
  pairs (encoded as `encBoolPair`, input bits flagged, then the raw certificate) with
  `x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ V(x, c)`. These are the standard classes (multi-stack machines
  simulate and are simulated by multitape Turing machines with polynomial overhead; binary
  alphabet). `P = NP` is `ClassP = ClassNP`.
* "NP-hard to approximate within α": where the text says it means "a polynomial-time
  algorithm ... would imply P = NP" (Max-Cut thm:main, Min-UnCut sentence, 2CNF "in
  particular", VC "unless P = NP", DFVS "only if") I conclude `PEqNP`. Where only "is NP-hard"
  is said (VC corollary first sentence, 2CNF corollary first sentence) I state the Turing-style
  form "an α-approximation algorithm would put 3SAT in P" (`InP ThreeSAT`), the form the proofs
  in the excerpts actually derive ("would decide 3SAT"). I do not prove that 3SAT ∈ P implies
  P = NP (Cook-Levin), so the two forms are distinct statements here.
* An approximation algorithm is required to work on EVERY instance of the problem (every
  simple graph, every 2CNF list, every loopless digraph) and to return a feasible solution
  (an actual cover / feedback vertex set / feasible deletion set, with indices in range; any
  sign list is a cut). Size of a returned list is the number of distinct entries
  (`toFinset.card`). For Max-Cut and Min-UnCut a cut is given as a sign list read by
  `sideSet`: entries past the end count as `false`; every list is a legal bipartition.

3SAT.
* Variables are natural numbers, a literal is (variable, negation flag), a clause has EXACTLY
  three literals with repetitions (of literals or variables) allowed, a formula is a list of
  clauses (possibly empty; repeated clauses allowed), satisfiable means some assignment
  `ℕ → Bool` makes every clause have a true literal. No bound on occurrences of a variable and no
  promise. The texts only say "3SAT"; exactly-three with repetitions allowed is equivalent to
  at-most-three (pad a shorter clause by repeating a literal; an empty clause makes a formula
  trivially unsatisfiable), so NP-completeness is the standard one. Encoding: `encFormula3`.

ugt.tex.
* `UGInst K`: vertices `Fin n`, constraints a nonempty list of `(u, v, π)`, `π : Equiv.Perm K`;
  labeling `a : Fin n → K` satisfies `(u,v,π)` iff `a v = π (a u)`; value = (number of satisfied
  list entries) / (list length) in `ℚ`, the length being positive by `cons_ne_nil` (no division
  by zero). `val` = `Finset.sup'` over all labelings: the set of labelings is finite and nonempty
  (`K` nonempty), so the maximum exists and is attained; no default value is involved.
* Repeated constraints: a general instance may repeat list entries (the conventions allow
  repeated occurrences for intermediate instances). The final instance is required SIMPLE:
  the list of unordered endpoint pairs `{u, v}` has no duplicates, so at most one constraint per
  pair of vertices counted regardless of orientation (the stronger reading of "at most one
  constraint on each pair of opposite vertices"); in particular no repetitions and no loops.
* Bipartite: some `side : Fin n → Bool` with every constraint joining opposite sides. I do NOT
  require orientation from the left side (the text does not say; the left/right roles are
  symmetric in the statement).
* Translation: for each constraint some `c` with `π x = x + c` for all `x`, over
  `K = 𝔽₂^s = Fin s → ZMod 2`.
* Explicit encoding (`encUGF2 s`): `s`, `n`, then each constraint as endpoint indices and the
  full table of `π` (its images of the `2^s` vectors listed in a fixed order, each vector as
  `s` bits) -- "including the table of each permutation". Not the offsets alone.
* ε, δ are real and fixed; `∃ s ≥ 1, ∃ reduction` comes after `∀ ε δ`, so alphabet and polynomial
  depend only on ε, δ.
* "Resolves the Unique Games Conjecture ... usual edge-value formulation [Khot10, Conj 2.5]": the
  excerpt does not spell out the conjecture; it says it "asserts that systems of such
  constraints can be hard to approximate even when almost all constraints can be satisfied". I
  state the usual reading as an extra theorem `reading_ugc_conjecture`: for all ε, δ > 0 there
  is an alphabet size `q + 1` and a polynomial-time reduction from 3SAT to UG instances over
  `Fin (q + 1)` (arbitrary permutations, full tables, encoding `encUGFin`) with
  YES val ≥ 1 − ε, NO val ≤ δ. It follows from `reading_ugc` by monotonicity in ε, δ and
  relabelling `𝔽₂^s` as `Fin (2^s)`. This is my reading; the excerpt is not precise enough to
  pin the ranges of ε, δ or the notion of NP-hardness.

maxcut.tex.
* `α_GW` is defined as `sInf` of `{2 arccos ρ / (π (1 − ρ)) : −1 ≤ ρ < 1}`. The set is nonempty
  (ρ = 0 gives 1) and bounded below by 0 (arccos ≥ 0, π(1 − ρ) > 0), so `sInf` is the genuine
  infimum, not a junk value. arccos is only evaluated on [−1, 1). The minimum exists: the
  ratio is continuous on [−1, 1) and tends to +∞ as ρ → 1 (arccos ρ ~ sqrt(2(1 − ρ))), so
  the infimum over [−1, 1) is attained, i.e. equals the minimum of eq:gw-constant (≈ 0.8786).
  Moreover `alphaGW < α` iff some ρ ∈ [−1, 1) has ratio < α, which is all the statement uses.
* `B(t) = (2/π) arcsin t`, only used for t ∈ (0, 1) (inside arcsin's domain).
* thm:main: for every real α with α_GW < α ≤ 1, if a polynomial-time algorithm on simple
  unweighted graphs always returns a cut of size ≥ α · MaxCut(G), then P = NP (the meaning the
  text gives). The algorithm need only work on simple unweighted graphs ("This holds for
  simple unweighted graphs").
* thm:gap: graphs with a rational probability distribution on the edge list (`WGraph`):
  nonnegative rational weights summing to one; LOOPS ALLOWED (the proof of thm:main deletes
  loops afterwards, so the gap graphs may have them) and repeated edges allowed (a list).
  Zero weights allowed. Val is the maximum crossing weight over all vertex subsets.
  "NP-hard to distinguish" is stated as a polynomial-time reduction from 3SAT (an NP-complete
  problem) mapping satisfiable formulas to YES graphs and unsatisfiable ones to NO graphs;
  this is what the proof of thm:main uses ("distinguishes the NP-hard promise cases"). t is a
  fixed rational, ε a fixed real constant in (0, (t − B(t))/4).

vertexcover.tex.
* Simple graph `SGraph`: vertices `0..n−1`, edge list, no loops, no two edges on the same
  unordered pair. τ(G) = `Nat.find` of the least k with a cover of size ≤ k (the vertex set is
  a cover, so existence is proved; no junk). Inequalities strict and in ℚ, with |V(G)| = n.
  m is a fixed natural ≥ 4 and the reduction comes after it.
* Corollary: α real with 1 ≤ α < 2; first sentence -> `InP ThreeSAT`; second sentence
  (unless P = NP, no deterministic polynomial algorithm achieves 2 − ε for fixed ε ∈ (0, 1])
  stated separately as `reading_vc_hardness_unless` with conclusion `PEqNP`, because it is a
  separate sentence with its own quantifier and the conclusion P = NP.

minuncut.tex.
* Uncut_G(S) counts edges with both ends on the same side; OPT_uncut is the minimum over
  `S ⊆ V` (both parts may be empty), via `Nat.find` with witness `S = ∅` (no junk).
* thm:main: for fixed natural K ≥ 2, a polynomial-time map φ ↦ (G, k), output encoded as the
  explicit graph followed by k in binary; k ≥ 1; satisfiable ⇒ OPT ≤ k; unsatisfiable ⇒
  OPT > K k. "Graph size, work and bit complexity polynomial in the bit length of φ" is
  implied by polynomial running time on the binary encoding (output length ≤ steps up to a
  constant).
* The sentence "a deterministic polynomial-time C-approximation would imply P = NP" (every
  real C > 1) is stated separately as `reading_minuncut_approx`: it is a separate claim.
* The NP ⊆ RP sentence (randomized approximation) needs randomized machines and the class RP,
  which is new machinery; I did NOT state it.
* 2CNF clause deletion: a formula is an explicit list of clauses of exactly two literals
  (unit cost per occurrence); a deletion set is a set of occurrence indices; OPT_del is the
  least size of a deletion set leaving a satisfiable formula (`Nat.find`, witness: delete all).
  The corollary's two sentences are stated as a conjunction in `reading_minuncut_2cnf`:
  (C-approximation ⇒ 3SAT ∈ P) ∧ (C-approximation ⇒ P = NP).

dfvs.tex.
* Digraph: vertices `0..n−1`, arc list, no loops, no repeated arcs; opposite arcs allowed.
  `G − F` acyclic: no directed cycle in the induced digraph on the vertices outside F, defined
  as: no vertex reaches itself by a positive-length walk avoiding F (`Relation.TransGen`);
  a closed walk contains a directed cycle, so this is "no directed cycle". DFVS = least |F|
  (`Nat.find`; F = whole vertex set is a witness, proved), so the minimum exists.
* thm:main: "reduction from an NP-hard promise problem" is stated as: for every language L in
  NP there is a deterministic polynomial-time map g on words with g(x) = (G, k), k > 0,
  x ∈ L ⇒ DFVS(G) ≤ k, x ∉ L ⇒ DFVS(G) > A k. This is equivalent to the text: composing a
  Karp reduction from L to the NP-hard promise problem with the theorem's reduction gives g;
  conversely the gap problem itself is then an NP-hard promise problem with the identity
  reduction. The promise problem and polynomial may depend on A (∀ A first).
* The "only if" direction of "an A-approximation exists iff P = NP" is stated as its own
  theorem `reading_dfvs_approx` (it is the meaning of "NP-hard to approximate within A").
  The "if" direction, feedback arc set, and no-opposite-arcs sentences are not stated.

Junk values avoided: no ℕ subtraction (only `1 - ε` etc. in ℝ/ℚ), no division by zero (UG list
nonempty; `1/m` with m ≥ 4; `/4`, `/2`, `/π` with π > 0), every max/min is `sup'`/`Finset.sup`
over a nonempty set or `Nat.find` with a proved witness, `sInf` only of a nonempty set bounded
below (argued above), arccos/arcsin only inside [−1, 1], no `Nat.card`/`ncard`, no
`Classical.choose` (classical decidability only for `Nat.find`).
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


namespace ReaderB

/-! Reader B's reading of O155. All definitions are written from the five sources; see the comment block at the
end for ambiguities and choices. -/

/-! ## Machine model -/

/-- Polynomial-time computability of `f : α → β` between encoded objects, with Mathlib's multi-stack Turing
machines (`FinTM2`, `TM2ComputableInPolyTime`: the machine outputs `eb (f a)` on input `ea a` within
`time.eval (ea a).length` steps, input and output alphabets identified with `Bool`).
Extra requirement of mine: every stack alphabet `Γ k` is finite (Mathlib asks it only for the input stack). -/
def PolyTime {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) : Prop :=
  ∃ c : Turing.TM2ComputableInPolyTime ea eb f, ∀ k, Finite (c.tm.Γ k)

/-! ## Encodings (all concrete) -/

/-- Self-delimiting binary encoding of a natural number: binary digits (little endian), each doubled,
then the terminator `true,false`. -/
def encNat (n : ℕ) : List Bool := (n.bits.flatMap fun b => [b, b]) ++ [true, false]

/-- Encoding of a nonnegative rational: numerator and denominator in binary. -/
def encQ (q : ℚ) : List Bool := encNat q.num.toNat ++ encNat q.den

/-- Pairing of two words, used to give inputs to verifiers. -/
def encPair (p : List Bool × List Bool) : List Bool :=
  (p.1.flatMap fun b => [b, b]) ++ [true, false] ++ p.2

/-! ## P and NP, languages over `Bool` -/

/-- `L ∈ P`: decided by a polynomial-time deterministic machine. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ d : List Bool → Bool, PolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) d ∧
    ∀ w, L w ↔ d w = true

/-- `L ∈ NP`: a polynomial-time verifier and a polynomial bound on certificate length. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    PolyTime encPair (fun b : Bool => [b]) V ∧
    ∀ w, L w ↔ ∃ c : List Bool, c.length ≤ p.eval w.length ∧ V (w, c) = true

/-- `P = NP`. -/
def PEqNP : Prop := ∀ L : List Bool → Prop, InNP L ↔ InP L

/-! ## 3SAT -/

/-- A literal: variable index and polarity (`true` = positive occurrence). -/
abbrev Lit := ℕ × Bool

/-- A clause: exactly three literals (repetitions allowed). -/
abbrev Clause3 := Lit × Lit × Lit

/-- A 3CNF formula: a list of clauses. -/
abbrev CNF3 := List Clause3

def litHolds (a : ℕ → Bool) (l : Lit) : Prop := a l.1 = l.2

def clause3Holds (a : ℕ → Bool) (c : Clause3) : Prop :=
  litHolds a c.1 ∨ litHolds a c.2.1 ∨ litHolds a c.2.2

/-- Satisfiability by an assignment of all natural-number variables. -/
def Sat (φ : CNF3) : Prop := ∃ a : ℕ → Bool, ∀ c ∈ φ, clause3Holds a c

def encLit (l : Lit) : List Bool := l.2 :: encNat l.1

def encClause3 (c : Clause3) : List Bool := encLit c.1 ++ encLit c.2.1 ++ encLit c.2.2

/-- Binary encoding of a formula: concatenation of the clause encodings. -/
def encCNF3 (φ : CNF3) : List Bool := φ.flatMap encClause3

/-! ## Unique Games -/

/-- A Unique Games instance with vertex set `Fin n`, alphabet `K`, nonempty list of oriented constraints. -/
structure UGInstance (K : Type) where
  n : ℕ
  cons : List (Fin n × Fin n × Equiv.Perm K)
  cons_ne : cons ≠ []

/-- The labeling `a` satisfies the constraint `(u, v, π)`: `a v = π (a u)`. -/
noncomputable def UGInstance.value {K : Type} [DecidableEq K] (G : UGInstance K) (a : Fin G.n → K) : ℝ :=
  ((G.cons.countP fun e => decide (a e.2.1 = e.2.2 (a e.1)) : ℕ) : ℝ) / (G.cons.length : ℝ)

/-- `val(G)`: maximum over labelings (a supremum over a finite nonempty family, so it is attained). -/
noncomputable def UGInstance.val {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (G : UGInstance K) : ℝ :=
  ⨆ a : Fin G.n → K, G.value a

/-- Simple bipartite: a two-sided partition with every constraint between opposite sides, and no two
constraints (in either orientation) on the same unordered pair of vertices. -/
def UGInstance.SimpleBipartite {K : Type} (G : UGInstance K) : Prop :=
  (∃ side : Fin G.n → Bool, ∀ e ∈ G.cons, side e.1 ≠ side e.2.1) ∧
  (G.cons.map fun e => Sym2.mk (e.1, e.2.1)).Nodup

/-- The alphabet `𝔽₂^s`. -/
abbrev Vec (s : ℕ) := Fin s → ZMod 2

/-- Every constraint is a translation `a v = a u + c`. -/
def Translations {s : ℕ} (G : UGInstance (Vec s)) : Prop :=
  ∀ e ∈ G.cons, ∃ c : Vec s, e.2.2 = Equiv.addRight c

/-- Explicit encoding of an instance given an enumeration `elems` of the alphabet and a code `encK` of letters:
`n`, then per constraint `u`, `v` and the full table `x ↦ π x` over `elems`. -/
def encUGWith {K : Type} (elems : List K) (encK : K → List Bool) (G : UGInstance K) : List Bool :=
  encNat G.n ++ G.cons.flatMap fun e =>
    encNat e.1.val ++ encNat e.2.1.val ++ elems.flatMap fun x => encK (e.2.2 x)

def vecOfIdx (s j : ℕ) : Vec s := fun i => if j.testBit i.val then 1 else 0

def vecElems (s : ℕ) : List (Vec s) := (List.range (2 ^ s)).map (vecOfIdx s)

def vecEnc {s : ℕ} (x : Vec s) : List Bool := (List.finRange s).map fun i => decide (x i = 1)

def encUGVec (s : ℕ) (G : UGInstance (Vec s)) : List Bool := encUGWith (vecElems s) vecEnc G

/-- Theorem thm:ugc. -/
theorem reading_ugc :
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      ∃ s : ℕ, 1 ≤ s ∧ ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ G : UGInstance (Vec s),
          G.SimpleBipartite ∧ Translations G ∧ f (encCNF3 φ) = encUGVec s G ∧
          (Sat φ → 1 - ε ≤ G.val) ∧ (¬ Sat φ → G.val ≤ δ) := sorry

/-- Extra: "the result resolves the Unique Games Conjecture", reading the conjecture as: for every
`ε, δ > 0` there is an alphabet size (here `q + 1`) such that distinguishing val ≥ 1-ε from val ≤ δ is
NP-hard (3SAT reduces to it), over arbitrary Unique Games instances. -/
theorem reading_ugc_conjecture :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ q : ℕ, ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ G : UGInstance (Fin (q + 1)),
          f (encCNF3 φ) = encUGWith (List.finRange (q + 1)) (fun x => encNat x.val) G ∧
          (Sat φ → 1 - ε ≤ G.val) ∧ (¬ Sat φ → G.val ≤ δ) := sorry

/-! ## Weighted graphs and Max-Cut -/

/-- A weighted graph on `Fin n`: symmetric nonnegative rational weights on unordered pairs, loops allowed. -/
structure WGraph where
  n : ℕ
  w : Fin n → Fin n → ℚ
  symm : ∀ i j, w i j = w j i
  nonneg : ∀ i j, 0 ≤ w i j

/-- Sum of all edge weights (each unordered pair once, loops included). -/
def WGraph.total (G : WGraph) : ℚ := ∑ i, ∑ j, if i ≤ j then G.w i j else 0

/-- Weight of the cut given by signs `S`: edges `i < j` with different signs. -/
def WGraph.cutWeight (G : WGraph) (S : Fin G.n → Bool) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ S i ≠ S j then G.w i j else 0

/-- `MaxCut(G)`, a maximum over the finite nonempty set of sign vectors. -/
def WGraph.maxCut (G : WGraph) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty G.cutWeight

def WGraph.SimpleUnweighted (G : WGraph) : Prop :=
  (∀ i, G.w i i = 0) ∧ ∀ i j, G.w i j = 0 ∨ G.w i j = 1

def pairsLe (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i ≤ j).map fun j => (i, j)

def pairsLt (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i < j).map fun j => (i, j)

/-- Encoding of a weighted graph: `n`, then the weights of all pairs `i ≤ j` in order. -/
def encWGraph (G : WGraph) : List Bool :=
  encNat G.n ++ (pairsLe G.n).flatMap fun p => encQ (G.w p.1 p.2)

/-- The Goemans-Williamson ratio at inner product `ρ`. -/
noncomputable def gwRatio (ρ : ℝ) : ℝ := 2 * Real.arccos ρ / (Real.pi * (1 - ρ))

/-- `a` is the minimum of the ratio over `-1 ≤ ρ < 1` (attained and a lower bound). -/
def IsGW (a : ℝ) : Prop :=
  (∃ ρ : ℝ, -1 ≤ ρ ∧ ρ < 1 ∧ gwRatio ρ = a) ∧ ∀ ρ : ℝ, -1 ≤ ρ → ρ < 1 → a ≤ gwRatio ρ

/-- `B(t) = (2/π) arcsin t`. -/
noncomputable def Bfun (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

/-- Extra, guards against vacuity: the minimum defining `α_GW` exists. -/
theorem reading_gw_min_exists : ∃ a : ℝ, IsGW a := sorry

/-- Theorem thm:main of maxcut: an algorithm that on every simple unweighted graph returns a cut of weight at
least `α` times the maximum would give `P = NP`. -/
theorem reading_maxcut_main :
    ∀ a : ℝ, IsGW a → ∀ α : ℝ, a < α → α ≤ 1 →
      ∀ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f →
        (∀ G : WGraph, G.SimpleUnweighted →
          ∃ S : Fin G.n → Bool, f (encWGraph G) = List.ofFn S ∧
            α * (G.maxCut : ℝ) ≤ (G.cutWeight S : ℝ)) →
        PEqNP := sorry

/-- Theorem thm:gap of maxcut, as a Karp reduction from 3SAT. -/
theorem reading_maxcut_gap :
    ∀ t : ℚ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - Bfun t) / 4 →
      ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ G : WGraph,
          G.total = 1 ∧ f (encCNF3 φ) = encWGraph G ∧
          (Sat φ → (1 + (t : ℝ)) / 2 - ε ≤ (G.maxCut : ℝ)) ∧
          (¬ Sat φ → (G.maxCut : ℝ) ≤ (1 + Bfun t) / 2 + ε) := sorry

/-! ## Simple graphs, vertex cover, Min-UnCut -/

/-- A finite simple undirected graph on `Fin n`, as a symmetric loopless Boolean adjacency matrix. -/
structure Graph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

/-- Encoding: `n`, then the adjacency bit of every pair `i < j` in order. -/
def encGraph (G : Graph) : List Bool :=
  encNat G.n ++ (pairsLt G.n).flatMap fun p => [G.adj p.1 p.2]

def IsCover (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ i j, G.adj i j = true → i ∈ S ∨ j ∈ S

/-- `τ(G)`: least size of a vertex cover. The set is nonempty (the whole vertex set is a cover), so `sInf` on
`ℕ` is the true minimum. -/
noncomputable def Graph.tau (G : Graph) : ℕ := sInf {k | ∃ S : Finset (Fin G.n), IsCover G S ∧ S.card = k}

/-- Theorem thm:gap of vertexcover. -/
theorem reading_vc_gap :
    ∀ m : ℕ, 4 ≤ m →
      ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ G : Graph,
          f (encCNF3 φ) = encGraph G ∧
          (Sat φ → (G.tau : ℚ) < (1 / 2 + 1 / (m : ℚ)) * G.n) ∧
          (¬ Sat φ → (1 - 1 / (m : ℚ)) * G.n < G.tau) := sorry

/-- Corollary thm:hardness of vertexcover: an `α`-approximation algorithm (returns an actual cover of size at
most `α τ(G)` on every graph) would give `P = NP`. -/
theorem reading_vc_hardness :
    ∀ α : ℝ, 1 ≤ α → α < 2 →
      ∀ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f →
        (∀ G : Graph, ∃ S : Finset (Fin G.n),
          f (encGraph G) = List.ofFn (fun i => decide (i ∈ S)) ∧ IsCover G S ∧
          (S.card : ℝ) ≤ α * (G.tau : ℝ)) →
        PEqNP := sorry

/-- Extra: the second sentence of the corollary, for `2 - ε`, `ε ∈ (0, 1]`: unless `P = NP`, no such algorithm. -/
theorem reading_vc_two_minus_eps :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ¬ PEqNP →
      ¬ ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        (∀ G : Graph, ∃ S : Finset (Fin G.n),
          f (encGraph G) = List.ofFn (fun i => decide (i ∈ S)) ∧ IsCover G S ∧
          (S.card : ℝ) ≤ (2 - ε) * (G.tau : ℝ)) := sorry

/-- Number of edges inside a part, for the bipartition given by signs `S`. -/
def Graph.uncut (G : Graph) (S : Fin G.n → Bool) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ G.adj i j = true ∧ S i = S j then 1 else 0

/-- `OPT_uncut(G)`: minimum over all sign vectors (parts may be empty); finite nonempty family. -/
def Graph.optUncut (G : Graph) : ℕ := Finset.univ.inf' Finset.univ_nonempty G.uncut

/-- Theorem thm:main of minuncut. The output word is the graph encoding followed by the binary `k`. -/
theorem reading_minuncut_main :
    ∀ K : ℕ, 2 ≤ K →
      ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ (G : Graph) (k : ℕ),
          f (encCNF3 φ) = encGraph G ++ encNat k ∧ 1 ≤ k ∧
          (Sat φ → G.optUncut ≤ k) ∧ (¬ Sat φ → K * k < G.optUncut) := sorry

/-- Extra: the sentence "a deterministic polynomial-time `C`-approximation would imply `P = NP`" for real
`C > 1` (the algorithm returns a bipartition of uncut cost at most `C · OPT_uncut`). -/
theorem reading_minuncut_c_approx :
    ∀ C : ℝ, 1 < C →
      ∀ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f →
        (∀ G : Graph, ∃ S : Fin G.n → Bool,
          f (encGraph G) = List.ofFn S ∧ (G.uncut S : ℝ) ≤ C * (G.optUncut : ℝ)) →
        PEqNP := sorry

/-! ## Minimum 2CNF clause deletion -/

/-- A 2CNF clause: a disjunction of two literals. -/
abbrev Clause2 := Lit × Lit

def clause2Holds (a : ℕ → Bool) (c : Clause2) : Prop := litHolds a c.1 ∨ litHolds a c.2

def encCNF2 (F : List Clause2) : List Bool := F.flatMap fun c => encLit c.1 ++ encLit c.2

/-- `D` (a set of clause occurrences, by index) is a feasible deletion: the other occurrences are satisfiable. -/
def IsDeletion (F : List Clause2) (D : Finset (Fin F.length)) : Prop :=
  ∃ a : ℕ → Bool, ∀ i : Fin F.length, i ∉ D → clause2Holds a (F.get i)

/-- `OPT_del(F)`; the set is nonempty (delete everything), so `sInf` is the true minimum. -/
noncomputable def optDel (F : List Clause2) : ℕ :=
  sInf {k | ∃ D : Finset (Fin F.length), IsDeletion F D ∧ D.card = k}

/-- Corollary cor:min-2cnf-deletion, as a gap reduction from 3SAT (what "NP-hard to approximate within `C`"
means here; it is the form the proof establishes). -/
theorem reading_minuncut_2cnf :
    ∀ C : ℝ, 1 < C →
      ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ φ : CNF3, ∃ (F : List Clause2) (k : ℕ),
          f (encCNF3 φ) = encCNF2 F ++ encNat k ∧ 1 ≤ k ∧
          (Sat φ → optDel F ≤ k) ∧ (¬ Sat φ → C * (k : ℝ) < (optDel F : ℝ)) := sorry

/-- Extra: "in particular a deterministic polynomial-time `C`-approximation would imply `P = NP`"
(returns a feasible deletion set of size at most `C · OPT_del`). -/
theorem reading_minuncut_2cnf_approx :
    ∀ C : ℝ, 1 < C →
      ∀ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f →
        (∀ F : List Clause2, ∃ D : Finset (Fin F.length),
          f (encCNF2 F) = List.ofFn (fun i => decide (i ∈ D)) ∧ IsDeletion F D ∧
          (D.card : ℝ) ≤ C * (optDel F : ℝ)) →
        PEqNP := sorry

/-! ## Directed feedback vertex set -/

/-- A finite loopless digraph on `Fin n` (opposite arcs allowed). -/
structure Digraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  loopless : ∀ i, adj i i = false

def encDigraph (G : Digraph) : List Bool :=
  encNat G.n ++ (List.finRange G.n).flatMap fun i => (List.finRange G.n).map fun j => G.adj i j

/-- `G - F` has no directed cycle: no vertex outside `F` reaches itself by a nonempty directed walk inside
`G - F`. -/
def IsFVS (G : Digraph) (F : Finset (Fin G.n)) : Prop :=
  ∀ v, v ∉ F → ¬ Relation.TransGen (fun a b => a ∉ F ∧ b ∉ F ∧ G.adj a b = true) v v

/-- `DFVS(G)`; the set is nonempty (`F` = all vertices is feedback), so `sInf` is the true minimum. -/
noncomputable def Digraph.dfvs (G : Digraph) : ℕ := sInf {k | ∃ F : Finset (Fin G.n), IsFVS G F ∧ F.card = k}

/-- Theorem thm:main of dfvs: every language in NP reduces, in deterministic polynomial time, to pairs
`(G, k)`, `k ≥ 1`, with the YES/NO alternatives. -/
theorem reading_dfvs_main :
    ∀ A : ℝ, 1 ≤ A → ∀ L : List Bool → Prop, InNP L →
      ∃ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
        ∀ w : List Bool, ∃ (G : Digraph) (k : ℕ),
          f w = encDigraph G ++ encNat k ∧ 0 < k ∧
          (L w → G.dfvs ≤ k) ∧ (¬ L w → A * (k : ℝ) < (G.dfvs : ℝ)) := sorry

/-- Extra: the "only if" direction: a polynomial-time `A`-approximation (returns a feedback vertex set of size
at most `A · DFVS`) implies `P = NP`. -/
theorem reading_dfvs_approx :
    ∀ A : ℝ, 1 ≤ A →
      ∀ f : List Bool → List Bool,
        PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f →
        (∀ G : Digraph, ∃ F : Finset (Fin G.n),
          f (encDigraph G) = List.ofFn (fun i => decide (i ∈ F)) ∧ IsFVS G F ∧
          (F.card : ℝ) ≤ A * (G.dfvs : ℝ)) →
        PEqNP := sorry

/-
AMBIGUITIES AND CHOICES

Machine model. `PolyTime ea eb f` is Mathlib's `TM2ComputableInPolyTime ea eb f` plus my requirement that every
stack alphabet is finite. Mathlib requires only the input stack alphabet to be a `Fintype` (stack index type,
labels and states are finite by the structure); an infinite internal stack alphabet would let a machine do
unit-cost arithmetic on unbounded numbers, not an algorithm, so I forbid it. All alphabets are `Bool`.
Reductions are maps `List Bool → List Bool` on ALL words, computed in time polynomial in the word length, with
constraints only on words `encCNF3 φ` (resp. `w` for languages): on words that encode no formula the map is
unconstrained. The output is stated as `f (enc input) = enc output-object` for an existential output object,
so no decoder is needed; each encoding is self-delimiting (prefix-free pieces), hence the object is determined.

P, NP. Languages are predicates on `List Bool`. `InP`: some polynomial-time machine computes a Boolean `d`
with `L w ↔ d w = true`. `InNP`: a polynomial-time machine computes a Boolean verifier on the pair encoding
`encPair (w, c)`, and `L w ↔ ∃ c, |c| ≤ p(|w|) ∧ V(w,c)`. These are the textbook definitions. `PEqNP` asks
`NP ↔ P` for all languages (P ⊆ NP is true, so only one direction carries content).

3SAT. Variables are natural numbers; a literal is (variable, polarity); a clause has exactly three literals as
an ordered triple with repetitions allowed (so "at most three" is covered by repeating a literal, and the
problem is the standard NP-complete 3-CNF-SAT; the text does not say which). No restriction on occurrences and
no promise. A formula is a list of clauses (empty list allowed, satisfiable), satisfiability by an assignment
`ℕ → Bool`. Binary encoding: `encNat` (binary digits doubled, terminator), literal = polarity bit then
variable, clause = three literals, formula = concatenation; length is polynomial in the usual bit size.

Unique Games. Vertices are `Fin n`; the list is a `List` (repeats allowed in general), nonempty by a proof
field. `value` is the fraction of satisfied list entries as a real, `val` is `⨆` over labelings, a finite
nonempty family bounded by 1, so it is attained (needs `K` nonempty, assumed as an instance). "Simple": the
final instance has no repeated constraint and no two constraints on the same unordered pair, whatever the
orientation (`Sym2` list is `Nodup`; this also excludes loops via bipartiteness). Bipartite: existence of a
side function with each constraint between opposite sides; I do NOT require orientation from the left side,
since reversing a translation (`c = -c` over characteristic 2) preserves everything. Translations:
`π = addRight c`. Output encoding: `n`, then per constraint the two endpoint indices and the full table of the
permutation in a fixed enumeration of 𝔽₂^s (`vecElems`, indices read as bit vectors), each letter as `s` bits;
the alphabet size is fixed by `s`, so it is not written. Quantifier order: `ε, δ` first, then `s` and the
reduction (polynomial may depend on `ε, δ`). The intermediate weighted games of the conventions are not
formalized. The conjecture: the excerpt does not state it, only that it is the "usual edge-value formulation";
I give my reading (`reading_ugc_conjecture`) with arbitrary `ε, δ > 0`, alphabet `Fin (q+1)`, arbitrary
permutations; `q` depends on `ε, δ` and comes before the reduction. Whether it follows from `reading_ugc`
is a derivation (take min of ε, δ, 1/4, embed 𝔽₂^s into Fin (2^s)) that I do not claim formally.

Max-Cut. Weighted graph: rational symmetric nonnegative weight function on pairs, loops allowed (the proof
of thm:main deletes loops, so loops occur in thm:gap graphs). Multi-edges are merged by summing; this is the
standard weighted graph. Cut weight counts pairs `i < j` with different signs (loops never cross). Max cut is
`sup'` over all sign vectors, a nonempty finite family. `α_GW`: minimum over ρ in [-1, 1) of
`2 arccos ρ / (π (1 - ρ))`; `1 - ρ > 0` so no division junk, ρ in [-1,1] so arccos is in range. The minimum
exists since the ratio is continuous on [-1,1) and tends to infinity as ρ → 1 (arccos ρ ≈ sqrt(2(1-ρ))),
so `IsGW a` characterizes it (unique if exists); `reading_gw_min_exists` states existence to avoid vacuity.
It agrees with the formula on t in (-1,1] by ρ = -t; not formalized. `Bfun t = 2 arcsin t / π` is used only for
t in (0,1). thm:main: stated in the form the text gives: algorithm on every simple unweighted graph (0/1 weights,
zero diagonal) returning, as the word `ofFn S`, a cut with weight ≥ α · maxCut, implies `P = NP`. Inputs
are encoded by the same `encWGraph` (0/1 weights). thm:gap: Karp reduction from 3SAT to graphs with total
weight one (a rational probability distribution on pairs incl. loops), `t` rational, `ε` real (any real
satisfying the bound; the reduction may depend on `t, ε`); this is "NP-hard to distinguish" since a decider
for the promise problem would decide 3SAT. Real comparisons use casts of rationals; no junk values.

Vertex cover. Graph: symmetric loopless Boolean adjacency; output lists the adjacency bits. `τ` by `sInf` of
a set containing `|V|`, true minimum. Strict inequalities in ℚ, `m ≥ 4` so `1/m` is fine. The approximation
algorithm must return, for every graph, a word `ofFn (· ∈ S)` for a genuine cover `S` with `|S| ≤ α τ`.
The sentence about `2 - ε` is stated separately (`reading_vc_two_minus_eps`) as "if not P = NP then no such
algorithm", with α = 2 - ε in [1, 2).

Min-UnCut. `uncut` counts edges with both ends on one side (ℕ sum of ones); `optUncut` is `inf'` over all sign
vectors (parts may be empty). Theorem: the output word is the graph encoding followed by `encNat k` (binary,
self-delimiting); strict `K k < OPT`, `k ≥ 1`, ℕ products only. "Graph size, work, bit complexity polynomial"
is captured by the polynomial running time of the machine (output length ≤ time). "No advice or oracle" is
captured by a single machine per `K`. The `C`-approximation sentence is `reading_minuncut_c_approx` (algorithm
returning a bipartition of uncut cost at most `C · OPT`, exact when OPT = 0). The NP ⊆ RP remark is NOT stated
(would need a randomized machine model).

2CNF deletion. Clauses are ordered pairs of literals, repeated literals allowed (unit clauses), the formula a
list; a deletion is a set of clause occurrences by index; feasible if the remaining occurrences are
satisfiable; `optDel` by `sInf`, set nonempty (delete all). `reading_minuncut_2cnf` is the gap reduction with
real `C > 1` and strict `C k < OPT_del` (what the proof yields with `K ≥ C`); `reading_minuncut_2cnf_approx`
is the "would imply P = NP" sentence. The identity OPT_del = min unsat is not restated.

DFVS. Digraph: Boolean adjacency, loopless, opposite arcs allowed; encoding lists all `n²` adjacency bits.
Acyclic: no directed cycle, i.e. no vertex outside `F` reaches itself by a positive-length walk within `G - F`
(`TransGen`); minimum exists as `F = V` works (`sInf` of a nonempty set). Theorem: the text says "a
reduction from an NP-hard promise problem" without naming it; I state: for every `A ≥ 1` and every
language `L ∈ NP`, a polynomial-time map `w ↦ (G, k)` with `k ≥ 1` and YES (`w ∈ L`) `DFVS ≤ k`, NO
`DFVS > A k`. This equals the text's claim because NP-hardness of a promise problem means exactly that every NP
language reduces to it with YES/NO preserved. The quantifier order: `A` and `L` first, then the machine
(polynomial depends on `A`, and on `L`). The "only if" direction is `reading_dfvs_approx`. Feedback arc set and
no-opposite-arcs sentences are not stated.

Junk values avoided: no ℕ subtraction; no division by zero (`1/m` with `m ≥ 4`; UG value divides by a
nonempty list length; GW denominator `π(1-ρ) > 0`); no `Finset.max'`/`min'` defaults (`sup'`/`inf'` with
`univ_nonempty`); `sSup`/`sInf` only on nonempty sets of naturals, with justification above; `iSup` only over a
finite nonempty family bounded by 1; arccos only on [-1,1], arcsin only on (0,1); `Finset.card` only on
`Finset`s of finite types.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


/-!
Blind reading C of the excerpts for the Unique Games and optimal approximation
thresholds program (target O). Only the brief and the five excerpts were read.
Every claim is a `sorry` theorem over the concrete definitions in this file.
Ambiguities and choices are listed in the comment block at the end of the file.
-/

namespace ReaderC

noncomputable section

/-! ### Binary encodings over `Bool`

All encodings are concrete functions. Numbers are self-delimiting: a unary
length prefix, a `false` separator, then the big-endian binary digits. -/

/-- Big-endian binary digits of `n` without leading zeros; `binDigits 0 = []`. -/
def binDigits (n : ℕ) : List Bool :=
  if h : n = 0 then [] else binDigits (n / 2) ++ [decide (n % 2 = 1)]
termination_by n
decreasing_by omega

/-- Self-delimiting binary encoding of a natural number. -/
def encNum (n : ℕ) : List Bool :=
  List.replicate (binDigits n).length true ++ (false :: binDigits n)

/-- A list of naturals: its length, then each entry. -/
def encList (l : List ℕ) : List Bool :=
  encNum l.length ++ l.flatMap encNum

/-- Encoding of a pair of words, used for verifier inputs. -/
def encPair (p : List Bool × List Bool) : List Bool :=
  encNum p.1.length ++ p.1 ++ p.2

/-! ### 3SAT -/

/-- A literal: variable `var : ℕ` and sign `neg` (true means negated). -/
structure PLit where
  var : ℕ
  neg : Bool

/-- A clause with exactly three literal slots (repetitions allowed). -/
structure Clause3 where
  l1 : PLit
  l2 : PLit
  l3 : PLit

/-- A 3-CNF formula: a list of clauses. -/
abbrev CNF3 := List Clause3

/-- Literal truth under an assignment `a : ℕ → Bool`. -/
def litTrue (a : ℕ → Bool) (l : PLit) : Prop :=
  (a l.var != l.neg) = true

def clauseTrue (a : ℕ → Bool) (C : Clause3) : Prop :=
  litTrue a C.l1 ∨ litTrue a C.l2 ∨ litTrue a C.l3

/-- Satisfiability: some assignment makes every clause true. -/
def Satisfiable3 (φ : CNF3) : Prop :=
  ∃ a : ℕ → Bool, ∀ C ∈ φ, clauseTrue a C

/-- Encoding of a literal: sign bit, then the encoded variable. -/
def encLit (l : PLit) : List Bool :=
  l.neg :: encNum l.var

/-- Encoding of a 3-CNF formula: clause count, then the literals in order. -/
def encCNF3 (φ : CNF3) : List Bool :=
  encNum φ.length ++ φ.flatMap (fun C => encLit C.l1 ++ encLit C.l2 ++ encLit C.l3)

/-! ### Two-literal CNF and clause deletion -/

/-- A 2CNF formula: an explicit list of two-literal disjunctions. -/
abbrev TwoCNF := List (PLit × PLit)

def twoTrue (a : ℕ → Bool) (p : PLit × PLit) : Prop :=
  litTrue a p.1 ∨ litTrue a p.2

/-- `D` (a set of clause indices) is a feasible deletion set: the clauses
with indices outside `D` are simultaneously satisfiable. -/
def delFeasible (F : TwoCNF) (D : Finset ℕ) : Prop :=
  ∃ a : ℕ → Bool, ∀ (i : ℕ) (h : i < F.length), i ∉ D → twoTrue a (F.get ⟨i, h⟩)

/-- OPT_del: the minimum size of a feasible deletion set of clause occurrences
(unit cost). The set is nonempty (delete everything), so `sInf` is the minimum. -/
def OPTdel (F : TwoCNF) : ℕ :=
  sInf {c : ℕ | ∃ D : Finset ℕ, D ⊆ Finset.range F.length ∧ delFeasible F D ∧ c = D.card}

def encTwoCNF (F : TwoCNF) : List Bool :=
  encNum F.length ++ F.flatMap (fun p => encLit p.1 ++ encLit p.2)

/-! ### Simple undirected graphs (unweighted) -/

/-- A graph on vertices `0, …, n-1` with an explicit edge list. -/
structure VGraph where
  n : ℕ
  edges : List (ℕ × ℕ)

/-- Finite simple undirected graph: endpoints in range, no loops, and no
unordered pair of endpoints listed twice. -/
def VGraph.WF (G : VGraph) : Prop :=
  (∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2) ∧ (G.edges.map Sym2.mk).Nodup

/-- `S` meets every edge. -/
def VGraph.IsCover (G : VGraph) (S : Finset ℕ) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S

/-- τ(G): the minimum vertex cover size (covers taken inside `range n`). -/
def VGraph.tau (G : VGraph) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ G.IsCover S ∧ S.card = k}

/-- Number of edges crossing the bipartition `(S, range n \ S)`. -/
def VGraph.cross (G : VGraph) (S : Finset ℕ) : ℕ :=
  (G.edges.filter (fun e => decide ((e.1 ∈ S) ≠ (e.2 ∈ S)))).length

/-- Uncut_G(S): number of edges with both endpoints on the same side. -/
def VGraph.uncut (G : VGraph) (S : Finset ℕ) : ℕ :=
  (G.edges.filter (fun e => decide ((e.1 ∈ S) = (e.2 ∈ S)))).length

/-- Maximum cut size (unweighted). -/
def VGraph.maxCut (G : VGraph) : ℕ :=
  sSup {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ c = G.cross S}

/-- OPT_uncut(G): minimum of Uncut_G(S) over all partitions S ⊆ range n. -/
def VGraph.optUncut (G : VGraph) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ c = G.uncut S}

def encVGraph (G : VGraph) : List Bool :=
  encNum G.n ++ encNum G.edges.length ++
    G.edges.flatMap (fun e => encNum e.1 ++ encNum e.2)

/-- A graph together with a binary positive integer `k`. -/
def encVGraphK (p : VGraph × ℕ) : List Bool :=
  encVGraph p.1 ++ encNum p.2

/-- An α-approximate vertex cover of `G`, as an output list of vertices:
an actual cover inside range n whose size is at most α τ(G). -/
def VCApprox (α : ℝ) (G : VGraph) (L : List ℕ) : Prop :=
  (∀ v ∈ L, v < G.n) ∧ G.IsCover L.toFinset ∧ ((L.toFinset.card : ℕ) : ℝ) ≤ α * (G.tau : ℝ)

/-! ### Weighted graphs (rational weights, loops allowed) -/

/-- Weighted graph on `0, …, n-1`; edges `(u, v, w)` with rational weight `w`. -/
structure WGraph where
  n : ℕ
  edges : List (ℕ × ℕ × ℚ)

/-- Weight of the edges crossing the cut `(S, range n \ S)`. -/
def WGraph.cutWeight (G : WGraph) (S : Finset ℕ) : ℚ :=
  ((G.edges.filter (fun e => decide ((e.1 ∈ S) ≠ (e.2.1 ∈ S)))).map (fun e => e.2.2)).sum

/-- MaxCut(G) = Val(G) when the weights sum to one. The set is finite and
contains the value of `S = ∅`, so the supremum is a maximum. -/
def WGraph.maxCut (G : WGraph) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧ x = (G.cutWeight S : ℝ)}

/-- A rational probability distribution on the edges: nonnegative weights
summing to one, endpoints in range. -/
def WGraph.IsDistribution (G : WGraph) : Prop :=
  (∀ e ∈ G.edges, e.1 < G.n ∧ e.2.1 < G.n ∧ 0 ≤ e.2.2) ∧
    (G.edges.map (fun e => e.2.2)).sum = 1

/-- Encoding of a rational: sign bit, numerator magnitude, denominator. -/
def encRat (q : ℚ) : List Bool :=
  decide (q < 0) :: (encNum q.num.natAbs ++ encNum q.den)

def encWGraph (G : WGraph) : List Bool :=
  encNum G.n ++ encNum G.edges.length ++
    G.edges.flatMap (fun e => encNum e.1 ++ encNum e.2.1 ++ encRat e.2.2)

/-- α_GW of eq:gw-constant: the infimum of 2 arccos ρ / (π (1 - ρ)) over
-1 ≤ ρ < 1. The set is nonempty (ρ = -1 gives 1) and bounded below by 0. -/
def GWconst : ℝ :=
  sInf {r : ℝ | ∃ ρ : ℝ, -1 ≤ ρ ∧ ρ < 1 ∧ r = 2 * Real.arccos ρ / (Real.pi * (1 - ρ))}

/-- B(t) = (2/π) arcsin t, for 0 < t < 1. -/
def Bfun (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin t

/-! ### Unique Games instances over K = 𝔽₂^s -/

/-- A Unique Games instance over the alphabet `K`: `n` vertices `Fin n`, and a
list of oriented constraints `(u, v, π)` meaning `a v = π (a u)`. -/
structure UGInst (K : Type) where
  n : ℕ
  cons : List (Fin n × Fin n × Equiv.Perm K)

/-- Fraction of satisfied constraints under a labeling. Division by the list
length: the value is 0 for an empty list, so nonemptiness is stated separately. -/
def UGInst.ugValueAt {K : Type} [DecidableEq K] (I : UGInst K) (a : Fin I.n → K) : ℝ :=
  ((I.cons.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℕ) : ℝ) /
    (I.cons.length : ℝ)

/-- val(G): the maximum value over all labelings (the labeling set is finite and
nonempty, so this is a maximum). -/
def UGInst.val {K : Type} [DecidableEq K] (I : UGInst K) : ℝ :=
  ⨆ a : Fin I.n → K, I.ugValueAt a

/-- Simple bipartite: some two-coloring `side` puts every constraint between
opposite sides (orientation either way), and the unordered opposite pairs
are pairwise distinct (the key is (left, right) for each constraint). -/
def UGInst.SimpleBip {K : Type} (I : UGInst K) : Prop :=
  ∃ side : Fin I.n → Bool, (∀ e ∈ I.cons, side e.1 ≠ side e.2.1) ∧
    (I.cons.map (fun e => if side e.1 then (e.2.1, e.1) else (e.1, e.2.1))).Nodup

/-- π is a translation x ↦ x + c on 𝔽₂^s. -/
def IsTransPerm {s : ℕ} (π : Equiv.Perm (Fin s → ZMod 2)) : Prop :=
  ∃ c : Fin s → ZMod 2, ∀ x, π x = x + c

def UGInst.AllTrans {s : ℕ} (I : UGInst (Fin s → ZMod 2)) : Prop :=
  ∀ e ∈ I.cons, IsTransPerm e.2.2

/-- The element of 𝔽₂^s with binary index `j` (bit i is the i-th coordinate). -/
def bitsOf (s j : ℕ) : Fin s → ZMod 2 :=
  fun i => ((j / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)

/-- The binary index of an element of 𝔽₂^s. -/
def idxOf (s : ℕ) (x : Fin s → ZMod 2) : ℕ :=
  ∑ i : Fin s, (x i).val * 2 ^ (i : ℕ)

/-- Encoding of a Unique Games instance over 𝔽₂^s: vertex count, constraint
count, and for each constraint its two endpoints and the full permutation table
(the binary index of π(x) for x = bitsOf 0, …, bitsOf (2^s - 1)). -/
def encUG (s : ℕ) (I : UGInst (Fin s → ZMod 2)) : List Bool :=
  encNum I.n ++ encNum I.cons.length ++
    I.cons.flatMap (fun e => encNum e.1.val ++ encNum e.2.1.val ++
      (List.range (2 ^ s)).flatMap (fun j => encNum (idxOf s (e.2.2 (bitsOf s j)))))

/-! ### Directed graphs -/

/-- A digraph on `0, …, n-1` with an explicit arc list. -/
structure DGraph where
  n : ℕ
  arcs : List (ℕ × ℕ)

/-- Finite loopless digraph without repeated arcs; opposite arcs allowed. -/
def DGraph.WF (G : DGraph) : Prop :=
  (∀ a ∈ G.arcs, a.1 < G.n ∧ a.2 < G.n ∧ a.1 ≠ a.2) ∧ G.arcs.Nodup

/-- There is a directed cycle inside the vertex set `S`: a nonempty list of distinct
vertices of `S` whose consecutive pairs (cyclically) are all arcs. -/
def DGraph.HasCycleOn (G : DGraph) (S : Finset ℕ) : Prop :=
  ∃ l : List ℕ, l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ S) ∧
    ∀ p ∈ l.zip (l.rotate 1), p ∈ G.arcs

/-- G - F is acyclic. -/
def DGraph.IsAcyclicAfter (G : DGraph) (F : Finset ℕ) : Prop :=
  ¬ G.HasCycleOn (Finset.range G.n \ F)

/-- DFVS(G): minimum size of F ⊆ range n with G - F acyclic (F = range n works,
so the set is nonempty and `sInf` is the minimum). -/
def DGraph.dfvs (G : DGraph) : ℕ :=
  sInf {c : ℕ | ∃ F : Finset ℕ, F ⊆ Finset.range G.n ∧ G.IsAcyclicAfter F ∧ c = F.card}

def encDGraph (G : DGraph) : List Bool :=
  encNum G.n ++ encNum G.arcs.length ++
    G.arcs.flatMap (fun a => encNum a.1 ++ encNum a.2)

def encDGraphK (p : DGraph × ℕ) : List Bool :=
  encDGraph p.1 ++ encNum p.2

/-! ### Machine model: deterministic polynomial time, finite stacks, NP, P -/

/-- `ea`/`eb` are encodings of the domain and codomain; `f` is computed by a
Mathlib TM2 machine in polynomial time, and every stack alphabet of the machine
is finite (Mathlib only forces the input alphabet to be a `Fintype`). -/
def PolyTimeFinite {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) : Prop :=
  ∃ h : Turing.TM2ComputableInPolyTime ea eb f, ∀ k : h.tm.K, Finite (h.tm.Γ k)

/-- P: languages over `Bool` decided by a polynomial-time machine. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ d : List Bool → Bool, (∀ w, d w = true ↔ w ∈ L) ∧
    PolyTimeFinite (id : List Bool → List Bool) (fun b : Bool => [b]) d

/-- NP: a polynomial-time verifier with certificates of polynomial length. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    (∀ w, w ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval w.length ∧ V (w, c) = true) ∧
    PolyTimeFinite encPair (fun b : Bool => [b]) V

/-- P = NP as classes of languages over `Bool`. -/
def PEqNP : Prop :=
  {L : Set (List Bool) | InP L} = {L : Set (List Bool) | InNP L}

/-- An NP-hard promise problem (Yes, No): every language in NP reduces, by a
polynomial-time map on words, into Yes on its members and into No on its
non-members. -/
def NPHardPromise (Yes No : Set (List Bool)) : Prop :=
  ∀ L : Set (List Bool), InNP L → ∃ f : List Bool → List Bool,
    PolyTimeFinite (id : List Bool → List Bool) (id : List Bool → List Bool) f ∧
      ∀ w, (w ∈ L → f w ∈ Yes) ∧ (w ∉ L → f w ∈ No)

/-! ### Theorems (all claims are `sorry`) -/

/-- Theorem thm:ugc, with the Unique Games instance, its shape, and the
two gap implications. The reduction is from 3SAT on formulas. -/
theorem reading_ugc :
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      ∃ s : ℕ, 1 ≤ s ∧ ∃ f : CNF3 → UGInst (Fin s → ZMod 2),
        PolyTimeFinite encCNF3 (encUG s) f ∧
        ∀ φ, (f φ).cons ≠ [] ∧ (f φ).SimpleBip ∧ (f φ).AllTrans ∧
          (Satisfiable3 φ → 1 - ε ≤ (f φ).val) ∧
          (¬ Satisfiable3 φ → (f φ).val ≤ δ) := by
  sorry

/-- The sentence "the result resolves the Unique Games Conjecture", read as: for
every ε, δ in (0, 1/2) there is an alphabet 𝔽₂^s for which the gap problem is
NP-hard (reduction from 3SAT with the two gap implications). Shape is not required. -/
theorem reading_ugc_conjecture :
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      ∃ s : ℕ, 1 ≤ s ∧ ∃ f : CNF3 → UGInst (Fin s → ZMod 2),
        PolyTimeFinite encCNF3 (encUG s) f ∧
        ∀ φ, (Satisfiable3 φ → 1 - ε ≤ (f φ).val) ∧
          (¬ Satisfiable3 φ → (f φ).val ≤ δ) := by
  sorry

/-- Theorem thm:main of the Max-Cut excerpt: for every fixed α with
α_GW < α ≤ 1, a polynomial-time algorithm that always returns a cut of
weight at least α times the maximum (on simple unweighted graphs) would
imply P = NP. -/
theorem reading_maxcut_main :
    ∀ α : ℝ, GWconst < α → α ≤ 1 →
      (∃ A : VGraph → List ℕ, PolyTimeFinite encVGraph encList A ∧
        ∀ G : VGraph, G.WF → (∀ v ∈ A G, v < G.n) ∧
          α * (G.maxCut : ℝ) ≤ (G.cross (A G).toFinset : ℝ)) → PEqNP := by
  sorry

/-- Theorem thm:gap of the Max-Cut excerpt: for a fixed rational t in (0,1) and
a real ε with 0 < ε < (t - B(t))/4, a polynomial-time reduction from 3SAT to
weighted graphs with a rational probability distribution on edges, with the
YES and NO value implications. -/
theorem reading_maxcut_gap :
    ∀ t : ℚ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - Bfun (t : ℝ)) / 4 →
      ∃ f : CNF3 → WGraph, PolyTimeFinite encCNF3 encWGraph f ∧
        ∀ φ, (f φ).IsDistribution ∧
          (Satisfiable3 φ → (1 + (t : ℝ)) / 2 - ε ≤ (f φ).maxCut) ∧
          (¬ Satisfiable3 φ → (f φ).maxCut ≤ (1 + Bfun (t : ℝ)) / 2 + ε) := by
  sorry

/-- Theorem thm:gap of the vertex cover excerpt: for every fixed integer m ≥ 4,
a polynomial-time reduction from 3SAT to finite simple graphs with the two
strict gap implications in terms of |V(G)|. -/
theorem reading_vc_gap :
    ∀ m : ℕ, 4 ≤ m →
      ∃ f : CNF3 → VGraph, PolyTimeFinite encCNF3 encVGraph f ∧
        ∀ φ, (f φ).WF ∧
          (Satisfiable3 φ → ((f φ).tau : ℝ) < (1 / 2 + 1 / (m : ℝ)) * ((f φ).n : ℝ)) ∧
          (¬ Satisfiable3 φ → ((f φ).tau : ℝ) > (1 - 1 / (m : ℝ)) * ((f φ).n : ℝ)) := by
  sorry

/-- Corollary thm:hardness, read as: for every fixed real α with 1 ≤ α < 2, a
polynomial-time α-approximation for Vertex Cover (an actual cover of size at most
α τ(G) on every simple graph) would imply P = NP. -/
theorem reading_vc_hardness :
    ∀ α : ℝ, 1 ≤ α → α < 2 →
      (∃ A : VGraph → List ℕ, PolyTimeFinite encVGraph encList A ∧
        ∀ G : VGraph, G.WF → VCApprox α G (A G)) → PEqNP := by
  sorry

/-- The sentence "unless P = NP, no deterministic polynomial-time algorithm achieves
factor 2 - ε for any fixed ε in (0, 1]", read as: such an algorithm would imply P = NP. -/
theorem reading_vc_2eps :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∃ A : VGraph → List ℕ, PolyTimeFinite encVGraph encList A ∧
        ∀ G : VGraph, G.WF → VCApprox (2 - ε) G (A G)) → PEqNP := by
  sorry

/-- Theorem thm:main of the Min-UnCut excerpt: for every fixed integer K ≥ 2, a
deterministic polynomial-time many-one reduction from 3SAT to pairs (G, k) with
k ≥ 1, the two gap implications, and polynomial output length. -/
theorem reading_minuncut_main :
    ∀ K : ℕ, 2 ≤ K →
      ∃ f : CNF3 → VGraph × ℕ, PolyTimeFinite encCNF3 encVGraphK f ∧
        (∃ p : Polynomial ℕ, ∀ φ, (encVGraphK (f φ)).length ≤ p.eval (encCNF3 φ).length) ∧
        ∀ φ, (f φ).1.WF ∧ 1 ≤ (f φ).2 ∧
          (Satisfiable3 φ → (f φ).1.optUncut ≤ (f φ).2) ∧
          (¬ Satisfiable3 φ → K * (f φ).2 < (f φ).1.optUncut) := by
  sorry

/-- The sentence "a deterministic polynomial-time C-approximation would imply P = NP"
for every real C > 1, read as an implication for approximations returning a
bipartition (given as a list of vertices on one side) of cost at most C OPT_uncut. -/
theorem reading_minuncut_C :
    ∀ C : ℝ, 1 < C →
      (∃ A : VGraph → List ℕ, PolyTimeFinite encVGraph encList A ∧
        ∀ G : VGraph, G.WF → (∀ v ∈ A G, v < G.n) ∧
          (G.uncut (A G).toFinset : ℝ) ≤ C * (G.optUncut : ℝ)) → PEqNP := by
  sorry

/-- Corollary cor:min-2cnf-deletion, read as: for every fixed real C > 1, a
polynomial-time C-approximation for minimum 2CNF clause deletion would imply
P = NP. The output is a list of clause indices; cost is its number of distinct
entries. -/
theorem reading_minuncut_2cnf :
    ∀ C : ℝ, 1 < C →
      (∃ A : TwoCNF → List ℕ, PolyTimeFinite encTwoCNF encList A ∧
        ∀ F : TwoCNF, (∀ i ∈ A F, i < F.length) ∧ delFeasible F (A F).toFinset ∧
          ((A F).toFinset.card : ℝ) ≤ C * (OPTdel F : ℝ)) → PEqNP := by
  sorry

/-- Theorem thm:main of the DFVS excerpt: for every fixed real A ≥ 1 there is an
NP-hard promise problem (Yes, No) and a deterministic polynomial-time reduction
from it to pairs (G, k) with k > 0, YES DFVS(G) ≤ k, and NO DFVS(G) > A k. -/
theorem reading_dfvs_main :
    ∀ A : ℝ, 1 ≤ A →
      ∃ Yes No : Set (List Bool), NPHardPromise Yes No ∧
        ∃ g : List Bool → DGraph × ℕ, PolyTimeFinite (id : List Bool → List Bool) encDGraphK g ∧
          ∀ w, (w ∈ Yes ∨ w ∈ No) → (g w).1.WF ∧ 0 < (g w).2 ∧
            (w ∈ Yes → ((g w).1.dfvs : ℝ) ≤ ((g w).2 : ℝ)) ∧
            (w ∈ No → A * ((g w).2 : ℝ) < ((g w).1.dfvs : ℝ)) := by
  sorry

/-- The "only if" direction stated in the DFVS excerpt: a deterministic
polynomial-time algorithm returning a feedback vertex set of size at most A DFVS(G),
for a fixed real A ≥ 1, would imply P = NP. -/
theorem reading_dfvs_approx :
    ∀ A : ℝ, 1 ≤ A →
      (∃ B : DGraph → List ℕ, PolyTimeFinite encDGraph encList B ∧
        ∀ G : DGraph, G.WF → (∀ v ∈ B G, v < G.n) ∧ G.IsAcyclicAfter (B G).toFinset ∧
          ((B G).toFinset.card : ℝ) ≤ A * (G.dfvs : ℝ)) → PEqNP := by
  sorry

/-!
## Comment block: ambiguities and choices

Computation model. Machines are Mathlib TM2 machines (`Turing.TM2ComputableInPolyTime`,
which uses `Turing.TM2OutputsInTime` and `Polynomial ℕ` for the time bound). Inputs and
outputs are `Bool` words via the concrete encodings above. `PolyTimeFinite` also requires
every stack alphabet `Γ k` to be `Finite`. Mathlib's `FinTM2` only requires the input
stack alphabet to be a `Fintype`, and allows infinite other stacks, which would not be an
algorithm. Everything else (states, function labels, stacks count) is finite already.
Maps are on structured objects (formulas, graphs, instances), with the machine receiving
the encoding. Nothing is said about words that encode no formula, since the claims only
concern the encodings of formulas.

Encodings. `encNum` is self-delimiting (unary length, separator, binary digits), so the
concatenations of encodings are parsable. Only the binary/bit complexity claims use these
explicitly. Rationals: sign bit, binary numerator magnitude, binary denominator.

3SAT. Choice: exactly three literal slots per clause (repetitions allowed; the text does not
restrict occurrences, so no restriction is added). Variables are naturals with no bound on
occurrences. Formula = list of clauses; satisfiable = some assignment `ℕ → Bool` satisfies
all clauses. This is the standard NP-complete 3SAT; repeated literals do not make it easier.
At-most-three clauses would also be NP-complete, so the choice does not change hardness.

P, NP, P = NP. P: languages over Bool decided by a deterministic polynomial-time machine.
NP: languages with a polynomial-time verifier and polynomially bounded certificates.
Standard. The text's forms: "would imply P = NP" (maxcut main, minuncut C, 2CNF,
DFVS approximation, VC corollary second sentence) are stated as implications
`(∃ polynomial-time algorithm with the guarantee) → PEqNP`. The algorithm is existentially
quantified in the hypothesis and is given by a concrete machine on encodings, not as a
variable.

"NP-hard to approximate within α" (maxcut main, VC corollary, minuncut C, 2CNF). The excerpts
give the implication "would imply P = NP" as the meaning for the Max-Cut theorem and
Min-UnCut. For the VC corollary and 2CNF, I read the "NP-hard" sentence in the same implication
form, since the excerpt gives no separate gap reduction. This is a choice; the strict gap
form is not stated for these.

Maximization/minimization values. ℕ sInf/sSup used for τ, OPT, DFVS and Max-Cut values on
finite sets (nonempty by construction; the empty set and unbounded sets are excluded as
noted in each definition). Real sSup/sInf for MaxCut(weighted) and GWconst; GWconst is the
infimum of the formula on [-1, 1) which is nonempty and bounded below by 0. The minimum is
attained (continuity; blow-up as ρ → 1), but the statement only needs the infimum.

Max-Cut (thm:main). "simple unweighted graphs": VGraph with WF. Cut quantity is the number of
crossing edges. The algorithm's cut is given as the list of vertices on one side. Val equals
MaxCut when weights sum to one (same function WGraph.maxCut; the sum condition is part of
the output claim in thm:gap).

Max-Cut (thm:gap). t : ℚ fixed rational in (0,1); ε : ℝ constant with 0 < ε < (t - B(t))/4.
Loops are allowed in WGraph (the text's proof deletes loops, so intermediate graphs have them).
Output graphs: distribution weights (nonnegative, summing to one). "NP-hard to distinguish" is
formalized as the existence of a polynomial-time reduction from 3SAT with the YES and NO
implications, which is the usual meaning for a promise problem.

Vertex cover (thm:gap). Graphs: VGraph with WF (simple, undirected, no repeated unordered
pairs). The output is explicit by the encoding. The bounds use |V(G)| = n.
Corollary: the first sentence is formalized via the implication (see above); the
"unless P = NP ... 2 - ε" sentence is reading_vc_2eps with the cover bound. An
α-approximation returns a list of vertices forming a cover of size at most α τ(G) (VCApprox).

Min-UnCut (thm:main). Output (G, k): G a VGraph with WF, k ≥ 1 encoded in binary. Gap
implications use OPT_uncut(G) as the minimum over bipartitions S ⊆ range n (both parts may be
empty). K * k is in ℕ. Polynomial output length is stated explicitly (the brief asks for graph
size, work and bit complexity polynomial in the bit length of φ; the time bound in
PolyTimeFinite covers work, the explicit clause covers output size).
The NP ⊆ RP remark is not stated: Mathlib has no randomized machine model I could use without
new machinery.

2CNF deletion. Clause occurrences are indices of the list; a deletion set D is feasible iff the
clauses with indices outside D are simultaneously satisfiable. OPT_del is the minimum of |D|
over feasible D (nonempty: D = all indices). The proof's equivalence with OPT_uncut is not
stated.

Unique Games (thm:ugc). Instances: vertices Fin n, constraints (u, v, π) with π an
Equiv.Perm of K = 𝔽₂^s (Fin s → ZMod 2). Labelings: functions Fin n → K. Value: fraction of
satisfied constraints (real division). val = sup over labelings (a finite set, so a maximum);
nonemptiness of the constraint list is a separate conjunct (empty instance would have value
0 by the x/0 convention). Simple bipartite: there is a 2-coloring `side` with every constraint
between opposite colors, and the list of unordered opposite pairs (left, right) has no repeats
(no repeated constraint, so simple). Orientation: either direction is allowed (the text does
not fix it). Translations: π x = x + c for some c ∈ 𝔽₂^s. Output encoding: vertex count, the
constraint count, and for each constraint its endpoints and full permutation table (the
binary index of π(x) over all x with index < 2^s), which encodes the permutation tables
explicitly. The alphabet is 𝔽₂^s with s ≥ 1, chosen after ε, δ (quantifier order kept).
"Thus the result resolves UGC": reading_ugc_conjecture states the gap NP-hardness for
each ε, δ. The excerpt does not give Khot's formal statement, only "systems ... hard to
approximate even when almost all constraints can be satisfied". So I read the conjecture in
that gap form, and the alphabet is existentially quantified after ε, δ.

DFVS (thm:main). "NP-hard promise problem": reading as in the excerpt: there exists an
NP-hard promise problem (Yes, No) over words and a polynomial-time reduction from it to
instances (G, k). NP-hard is defined by reductions from every NP language on words
(NPHardPromise); the reduction is on words (eb = encDGraphK; input encoding id). Yes and No
need not be disjoint (a word in both would need an output that is both YES and NO, so
disjointness is implicit in the reduction). The WF, k > 0 and gap clauses are required only
on promise words (Yes ∪ No), since the text speaks of reductions from a promise problem. Digraphs:
loopless, no repeated arcs (parallel arcs excluded: the excerpt does not say they are allowed),
opposite arcs allowed. DFVS: minimum of |F| with F ⊆ range n and G - F acyclic; acyclic means
no list of distinct vertices in range n \ F whose consecutive pairs (cyclically) are arcs.
The "if and only if P = NP", the feedback-arc-set and no-opposite-arcs sentences are not
stated; the "only if" direction is reading_dfvs_approx, as its own theorem (the brief asked).

Extra theorems: reading_ugc_conjecture (UG conjecture gap form, separate because the
sentence "resolves UGC" is a claim), reading_vc_2eps (the displayed sentence),
reading_minuncut_C (the "C-approximation" sentence of Min-UnCut), reading_dfvs_approx (the
"only if" direction). Each is an extra statement because it is a separate sentence of the text
that is not a clause of the named main theorem.
-/

end

end ReaderC

end WrapC
