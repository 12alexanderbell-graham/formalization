import Mathlib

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
