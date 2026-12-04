import Mathlib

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
