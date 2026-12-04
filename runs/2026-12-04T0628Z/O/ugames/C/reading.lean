import Mathlib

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
