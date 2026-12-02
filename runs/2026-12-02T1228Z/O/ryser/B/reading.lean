import Mathlib

namespace ReaderB

/-! ## r-partite r-uniform hypergraphs -/

/-- A finite `r`-partite `r`-uniform hypergraph with disjoint parts `V 0, …, V (r-1)`: an edge
contains exactly one vertex from each part, so it is a tuple `e : (i : Fin r) → V i`; the edge
set is a set of such tuples (finite since each part is finite).  A vertex is a pair
`⟨i, v⟩ : Σ i, V i`; the parts are disjoint by construction. -/
structure PartiteHypergraph (r : ℕ) where
  V : Fin r → Type
  [fin : ∀ i, Fintype (V i)]
  E : Set ((i : Fin r) → V i)

attribute [instance] PartiteHypergraph.fin

namespace PartiteHypergraph

variable {r : ℕ} (H : PartiteHypergraph r)

/-- A vertex cover: a finite set of vertices meeting every edge. -/
def IsCover (C : Finset (Σ i, H.V i)) : Prop := ∀ e ∈ H.E, ∃ i, (⟨i, e i⟩ : Σ i, H.V i) ∈ C

/-- `t` is the covering number `τ(H)`: the least size of a vertex cover (a cover of size `t`
exists, and no cover is smaller).  Covers always exist (all vertices), so no junk value. -/
def IsCoveringNumber (t : ℕ) : Prop :=
  (∃ C : Finset (Σ i, H.V i), H.IsCover C ∧ C.card = t) ∧
    ∀ C : Finset (Σ i, H.V i), H.IsCover C → t ≤ C.card

/-- Two edges are disjoint if they share no vertex, i.e. differ in every coordinate. -/
def EdgesDisjoint (e f : (i : Fin r) → H.V i) : Prop := ∀ i, e i ≠ f i

/-- A matching: a finite set of pairwise disjoint edges. -/
def IsMatching (M : Finset ((i : Fin r) → H.V i)) : Prop :=
  (∀ e ∈ M, e ∈ H.E) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → H.EdgesDisjoint e f

/-- `m` is the matching number `ν(H)`: the largest size of a matching (the empty matching shows
existence; sizes are bounded since there are finitely many edges). -/
def IsMatchingNumber (m : ℕ) : Prop :=
  (∃ M : Finset ((i : Fin r) → H.V i), H.IsMatching M ∧ M.card = m) ∧
    ∀ M : Finset ((i : Fin r) → H.V i), H.IsMatching M → M.card ≤ m

/-- Intersecting: at least one edge, and any two distinct edges share a vertex. -/
def Intersecting : Prop :=
  H.E.Nonempty ∧ ∀ e ∈ H.E, ∀ f ∈ H.E, e ≠ f → ∃ i, e i = f i

end PartiteHypergraph

open PartiteHypergraph

/-! ## Ryser's covering conjecture -/

/-- Ryser's covering conjecture for a fixed `r`: `τ(H) ≤ (r-1) ν(H)` for every `r`-partite
`r`-uniform hypergraph (the inequality is in `ℤ`, so `r - 1` is no truncated subtraction). -/
def RyserFor (r : ℕ) : Prop :=
  ∀ (H : PartiteHypergraph r) (t m : ℕ), H.IsCoveringNumber t → H.IsMatchingNumber m →
    (t : ℤ) ≤ ((r : ℤ) - 1) * m

/-- Ryser's covering conjecture for all `r ≥ 2`. -/
def RyserConjecture : Prop := ∀ r : ℕ, 2 ≤ r → RyserFor r

/-- The intersecting case for a fixed `r`. -/
def RyserIntersectingFor (r : ℕ) : Prop :=
  ∀ (H : PartiteHypergraph r), H.Intersecting → ∀ (t m : ℕ),
    H.IsCoveringNumber t → H.IsMatchingNumber m → (t : ℤ) ≤ ((r : ℤ) - 1) * m

/-- The intersecting case of Ryser's conjecture for all `r ≥ 2`. -/
def RyserIntersectingConjecture : Prop := ∀ r : ℕ, 2 ≤ r → RyserIntersectingFor r

/-! ## The covering paper -/

/-- Covering paper, Theorem 1.1. -/
theorem readingCovering_thm_1_1 :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s % 3 = 2 →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n →
        ∃ H : PartiteHypergraph (s ^ n + 1), H.Intersecting ∧ H.IsCoveringNumber (s ^ n + 1) :=
  sorry

/-- Covering paper, "In particular, the intersecting case of the conjecture is false". -/
theorem readingCovering_intersecting_false : ¬ RyserIntersectingConjecture := sorry

/-- (Consequently Ryser's conjecture is false.) -/
theorem readingCovering_ryser_false : ¬ RyserConjecture := sorry

/-! ## The balanced paper -/

/-- Balanced paper, Theorem 1.1, every sentence: intersecting, `(q+1)`-partite `(q+1)`-uniform,
all parts of size `q + 1`, `τ(H) = q + 1`, and every vertex lies in an edge. -/
theorem readingBalanced_thm_1_1 :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ H : PartiteHypergraph (q + 1), H.Intersecting ∧
        (∀ i, Fintype.card (H.V i) = q + 1) ∧ H.IsCoveringNumber (q + 1) ∧
        (∀ i (v : H.V i), ∃ e ∈ H.E, e i = v) := sorry

/-- Balanced paper: "Since ν(H) = 1, this gives counterexamples": the hypergraphs have
`ν(H) = 1`, `τ(H) = q + 1 > q = (r - 1) ν(H)` with `r = q + 1`. -/
theorem readingBalanced_counterexamples :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ H : PartiteHypergraph (q + 1), H.Intersecting ∧
        (∀ i, Fintype.card (H.V i) = q + 1) ∧ (∀ i (v : H.V i), ∃ e ∈ H.E, e i = v) ∧
        H.IsMatchingNumber 1 ∧ H.IsCoveringNumber (q + 1) ∧
        ¬ ((q + 1 : ℕ) : ℤ) ≤ (((q + 1 : ℕ) : ℤ) - 1) * 1 := sorry

/-- Balanced paper: Ryser's conjecture fails even for intersecting hypergraphs with equal
parts. -/
theorem readingBalanced_ryser_false : ¬ RyserIntersectingConjecture := sorry

/-! ## Monochromatic tree covers -/

section Trees

variable {V : Type} {r : ℕ}

/-- An `r`-edge-colouring of the complete graph on `V`: `c : Sym2 V → Fin r` (values on
diagonal elements `s(x, x)` are never used). -/
abbrev Coloring (V : Type) (r : ℕ) := Sym2 V → Fin r

/-- The graph of colour `i`: `x ~ y` iff `x ≠ y` and the edge `xy` has colour `i`. -/
def colourGraph (c : Coloring V r) (i : Fin r) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c s(x, y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `S` is the vertex set of a monochromatic tree of colour `i`: a tree on the vertices `S`
all of whose edges have colour `i` (a singleton is a tree with no edges). -/
def IsMonoTree (c : Coloring V r) (S : Set V) : Prop :=
  ∃ (i : Fin r) (G : SimpleGraph S), G.IsTree ∧ ∀ x y, G.Adj x y → c s(x.1, y.1) = i

/-- `S` is the vertex set of a connected monochromatic subgraph of the complete graph. -/
def IsMonoConnected (c : Coloring V r) (S : Set V) : Prop :=
  ∃ (i : Fin r) (G : SimpleGraph S), G.Connected ∧ ∀ x y, G.Adj x y → c s(x.1, y.1) = i

/-- `S` is a maximal monochromatic component: a connected component of some colour graph
(including one-vertex components of vertices with no edge of that colour). -/
def IsMonoComponent (c : Coloring V r) (S : Set V) : Prop :=
  ∃ (i : Fin r) (x : V), S = {y | (colourGraph c i).Reachable x y}

/-- `n` is the least number of admissible vertex sets (`P`) whose union is all of `V`.  A
cover by `n` trees is a cover by `n` vertex sets each carrying a tree, and minimal covers have
distinct sets, so counting sets or trees gives the same minimum.  Covers by all singletons
exist, so there is no junk value. -/
def IsMinCover (P : Set V → Prop) (n : ℕ) : Prop :=
  (∃ F : Finset (Set V), (∀ S ∈ F, P S) ∧ (∀ v, ∃ S ∈ F, v ∈ S) ∧ F.card = n) ∧
    ∀ F : Finset (Set V), (∀ S ∈ F, P S) → (∀ v, ∃ S ∈ F, v ∈ S) → n ≤ F.card

/-- Covering paper, Corollary (tree covers): for `r = s^n + 1` some finite complete graph with
an `r`-edge-colouring needs exactly `r` monochromatic trees; the same with connected monochromatic
subgraphs and with maximal monochromatic components.  Three separate statements follow. -/
theorem readingCovering_cor_trees :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s % 3 = 2 →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (c : Coloring V (s ^ n + 1)),
          IsMinCover (IsMonoTree c) (s ^ n + 1) := sorry

theorem readingCovering_cor_connected :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s % 3 = 2 →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (c : Coloring V (s ^ n + 1)),
          IsMinCover (IsMonoConnected c) (s ^ n + 1) := sorry

theorem readingCovering_cor_components :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s % 3 = 2 →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (c : Coloring V (s ^ n + 1)),
          IsMinCover (IsMonoComponent c) (s ^ n + 1) := sorry

/-- Balanced paper, Corollary: trees. -/
theorem readingBalanced_cor_trees :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ (V : Type) (_ : Fintype V) (c : Coloring V (q + 1)),
        IsMinCover (IsMonoTree c) (q + 1) := sorry

/-- Balanced paper, Corollary: connected monochromatic subgraphs. -/
theorem readingBalanced_cor_connected :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ (V : Type) (_ : Fintype V) (c : Coloring V (q + 1)),
        IsMinCover (IsMonoConnected c) (q + 1) := sorry

end Trees

/-
Ambiguities and choices.

* Hypergraph model: parts `V i` (`i : Fin r`) are arbitrary finite types, so they are disjoint by
  construction; an edge is a choice function `(i : Fin r) → V i` (exactly one vertex per part).
  Parts may be empty (then there are no edges); isolated vertices are allowed (vertices in no
  edge); edge sets may be empty (`Intersecting` demands at least one edge, as in the text).
  Edges are a set of tuples (hence no repeated edges); this matches "hypergraph" as a set of edges.
* Vertex cover: `Finset (Σ i, V i)` meeting every edge; `τ` is stated as the predicate
  `IsCoveringNumber H t` (a cover of size `t` exists and every cover has size at least `t`), not as
  a `sInf`/`Nat.find`; same for `ν` (`IsMatchingNumber`, matchings as finite sets of pairwise
  vertex-disjoint edges, i.e. differing in every coordinate).
* Ryser's inequality is in `ℤ`: `t ≤ (r - 1) * m`.  For `r ≥ 2`, as in the text.  The intersecting
  case ranges over intersecting hypergraphs and keeps `ν` general (`ν = 1` for them).
* Intersecting: the excerpt of the covering paper breaks off after "every two distinct edges"; I
  read it as "share a vertex" (same as the balanced paper's definition).  Distinct edges sharing a
  vertex means `e i = f i` for some `i`.
* The statement "Since ν(H) = 1, this gives counterexamples" is not in the excerpt read; I stated it
  as `readingBalanced_counterexamples` per the brief, with `IsMatchingNumber H 1`.
* Theorem 1.1 of the covering paper: `s₀`, `n₀(s) ≥ 3` as existentials in the order of the text;
  `q = s^n` (the power is the hypergraph parameter `s ^ n + 1`).  The Corollary refers to "`s₀` and
  `n₀(s)` as in Theorem 1.1"; as a separate theorem I re-quantify `s₀`, `n₀` existentially.
* Balanced paper: `|V_i| = q + 1` via `Fintype.card`; "every vertex belongs to an edge" as
  `∀ i v, ∃ e ∈ E, e i = v`; the abstract says "exactly q+1 non-isolated vertices in each part",
  which together with the theorem sentences says the parts have `q + 1` vertices all non-isolated.
* Edge colourings: `c : Sym2 V → Fin r` on a finite vertex type `V` (the complete simple graph on
  `V`); values on diagonal elements are unused.  Monochromatic tree: a tree structure `G` on the
  vertex subtype `S` all of whose edges have one colour; singletons allowed.  Connected
  monochromatic subgraph: a connected graph on `S`, all edges of one colour.  Maximal
  monochromatic components: the vertex sets of connected components of a colour graph (also
  singletons, for vertices with no edge of that colour; such singletons are tree covers too).
* Minimum number: `IsMinCover P n`, a family of `P`-sets (`Finset (Set V)`) covering `V`; counted as
  vertex sets, which does not change the minimum (see the doc of `IsMinCover`).  No `sInf`, no
  `Nat.find`, no cardinality of an infinite set; all vertex types are `Fintype`.
* The corollary of the covering paper says "finite simple complete graph" with exactly `r` trees:
  the existential is over `V : Type` with `Fintype V`.
-/

end ReaderB
