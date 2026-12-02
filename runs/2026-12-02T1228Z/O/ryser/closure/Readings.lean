import Mathlib

/-! Target O, run 2026-12-02T1228Z: readers A, B, C of ryser, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1228Z/O/ryser/A/reading.lean

/-!
# Blind reading A of O108: counterexamples to Ryser's covering conjecture

Two papers: the covering paper (`covering.tex`) and the balanced paper (`balanced.tex`).
A finite hypergraph is a finite vertex type `V` with a finite set `E` of edges, each a
finite set of vertices. An `r`-partite structure is a map `part : V → Fin r` sending each
vertex to its part, so the parts `V_1, …, V_r` are disjoint and cover `V`.
-/

namespace ReaderA

/-! ## Hypergraphs -/

section Hypergraph

variable {V : Type} [Fintype V]

/-- `r`-partite `r`-uniform: every edge contains exactly one vertex from each part
(this forces every edge to have exactly `r` vertices). -/
def IsRPartiteUniform (r : ℕ) (part : V → Fin r) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i

/-- A vertex cover: a set of vertices meeting every edge. -/
def IsVertexCover (E : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ C, v ∈ e

/-- `τ(H) = t`: `t` is the minimum size of a vertex cover. -/
def CoveringNumberEq (E : Finset (Finset V)) (t : ℕ) : Prop :=
  IsLeast {c | ∃ C : Finset V, IsVertexCover E C ∧ C.card = c} t

/-- A matching: a set of pairwise disjoint edges. -/
def IsMatching (E : Finset (Finset V)) (M : Finset (Finset V)) : Prop :=
  M ⊆ E ∧ (M : Set (Finset V)).Pairwise Disjoint

/-- `ν(H) = m`: `m` is the maximum number of pairwise disjoint edges. -/
def MatchingNumberEq (E : Finset (Finset V)) (m : ℕ) : Prop :=
  IsGreatest {c | ∃ M, IsMatching E M ∧ M.card = c} m

/-- Intersecting: nonempty (at least one edge) and every two distinct edges share a vertex. -/
def IsIntersecting (E : Finset (Finset V)) : Prop :=
  E.Nonempty ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ v, v ∈ e ∧ v ∈ f

end Hypergraph

/-- Ryser's covering conjecture (eq:ryser): for every `r ≥ 2`, every finite `r`-partite
`r`-uniform hypergraph satisfies `τ(H) ≤ (r - 1) ν(H)` (computed in `ℤ`). -/
def RyserConjecture : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] (part : V → Fin r) (E : Finset (Finset V)),
    IsRPartiteUniform r part E → ∀ t m : ℕ, CoveringNumberEq E t → MatchingNumberEq E m →
      (t : ℤ) ≤ ((r : ℤ) - 1) * m

/-- The intersecting case of Ryser's covering conjecture: eq:ryser for intersecting
`r`-partite `r`-uniform hypergraphs, `r ≥ 2`. -/
def RyserConjectureIntersecting : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] (part : V → Fin r) (E : Finset (Finset V)),
    IsRPartiteUniform r part E → IsIntersecting E →
      ∀ t m : ℕ, CoveringNumberEq E t → MatchingNumberEq E m →
        (t : ℤ) ≤ ((r : ℤ) - 1) * m

/-- The hypergraph conclusion of the covering paper's Theorem 1.1 for `q`: a finite
intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph with `τ(H) = q + 1`. -/
def CoveringConclusion (q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (part : V → Fin (q + 1)) (E : Finset (Finset V)),
    IsRPartiteUniform (q + 1) part E ∧ IsIntersecting E ∧ CoveringNumberEq E (q + 1)

/-- Covering paper, Theorem 1.1 (first part). -/
theorem readingRyser_covering_thm11 :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s ≡ 2 [MOD 3] →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n → CoveringConclusion (s ^ n) := sorry

/-- Covering paper, Theorem 1.1: "In particular, the intersecting case of eq:ryser is false." -/
theorem readingRyser_covering_inParticular : ¬ RyserConjectureIntersecting := sorry

/-- The conclusion of the balanced paper's Theorem 1.1 for `q`: a finite intersecting
`(q+1)`-partite `(q+1)`-uniform hypergraph with all parts of size `q + 1`,
`τ(H) = q + 1`, and every vertex in some edge. -/
def BalancedConclusion (q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (part : V → Fin (q + 1)) (E : Finset (Finset V)),
    IsRPartiteUniform (q + 1) part E ∧ IsIntersecting E ∧
    (∀ i : Fin (q + 1), (Finset.univ.filter (fun v => part v = i)).card = q + 1) ∧
    CoveringNumberEq E (q + 1) ∧
    (∀ v : V, ∃ e ∈ E, v ∈ e)

/-- Balanced paper, Theorem 1.1 (every sentence). -/
theorem readingRyser_balanced_thm11 :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q → BalancedConclusion q := sorry

/-- Balanced paper: "Since `ν(H) = 1`, this gives counterexamples": the hypergraphs of
Theorem 1.1 have `ν(H) = 1` and violate eq:ryser with `r = q + 1`. -/
theorem readingRyser_balanced_counterexamples :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ (V : Type) (_ : Fintype V) (part : V → Fin (q + 1)) (E : Finset (Finset V)),
        IsRPartiteUniform (q + 1) part E ∧ IsIntersecting E ∧
        (∀ i : Fin (q + 1), (Finset.univ.filter (fun v => part v = i)).card = q + 1) ∧
        CoveringNumberEq E (q + 1) ∧ (∀ v : V, ∃ e ∈ E, v ∈ e) ∧
        MatchingNumberEq E 1 ∧
        ¬ (((q + 1 : ℕ) : ℤ) ≤ (((q + 1 : ℕ) : ℤ) - 1) * ((1 : ℕ) : ℤ)) := sorry

/-- Balanced paper: the counterexamples refute Ryser's conjecture (also in its intersecting
case). -/
theorem readingRyser_balanced_refutes :
    ¬ RyserConjecture ∧ ¬ RyserConjectureIntersecting := sorry

/-! ## Monochromatic tree covers -/

section Coloring

variable {W : Type} {r : ℕ}

/-- The graph of edges of color `i` in an `r`-edge-coloring `c` of the complete simple graph
on `W` (the color of the edge `{u, v}`, `u ≠ v`, is `c s(u, v)`; values on the diagonal
are ignored). `fromRel` gives `Adj u v ↔ u ≠ v ∧ (c s(u,v) = i ∨ c s(v,u) = i)`, and
`s(u,v) = s(v,u)`. -/
def colorGraph (c : Sym2 W → Fin r) (i : Fin r) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => c s(u, v) = i

/-- `S` is the vertex set of a monochromatic tree: for some color `i`, a tree on `S` all of
whose edges have color `i` (singletons allowed). -/
def IsMonoTree (c : Sym2 W → Fin r) (S : Set W) : Prop :=
  ∃ i : Fin r, ∃ T : SimpleGraph S, T ≤ (colorGraph c i).induce S ∧ T.IsTree

/-- `S` is the vertex set of a connected monochromatic subgraph. -/
def IsMonoConnected (c : Sym2 W → Fin r) (S : Set W) : Prop :=
  ∃ i : Fin r, ∃ T : SimpleGraph S, T ≤ (colorGraph c i).induce S ∧ T.Connected

/-- `S` is a maximal monochromatic component: a connected component of some color graph. -/
def IsMonoComponent (c : Sym2 W → Fin r) (S : Set W) : Prop :=
  ∃ i : Fin r, ∃ C : (colorGraph c i).ConnectedComponent, S = C.supp

/-- The minimum number of pieces of kind `P` needed to cover the vertices equals `n`:
`n` is the least `m` such that `m` sets of kind `P` (overlaps allowed) cover `W`. -/
def MinCoverEq (P : Set W → Prop) (n : ℕ) : Prop :=
  IsLeast {m | ∃ F : Fin m → Set W, (∀ j, P (F j)) ∧ (⋃ j, F j) = Set.univ} n

end Coloring

/-- The tree-cover conclusion of the covering paper's corollary for `r`: a finite simple
complete graph with an `r`-edge-coloring whose minimum number of monochromatic trees needed
to cover its vertices is exactly `r`; the same minimum for connected monochromatic
subgraphs and for maximal monochromatic components. -/
def CoveringTreeConclusion (r : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (c : Sym2 W → Fin r),
    MinCoverEq (IsMonoTree c) r ∧ MinCoverEq (IsMonoConnected c) r ∧
    MinCoverEq (IsMonoComponent c) r

/-- Covering paper, Corollary (tree covers), with `s₀`, `n₀(s)` as in Theorem 1.1. -/
theorem readingRyser_covering_corollary :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s ≡ 2 [MOD 3] →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n →
        CoveringConclusion (s ^ n) ∧ CoveringTreeConclusion (s ^ n + 1) := sorry

/-- Balanced paper, Corollary (tree covers): for every sufficiently large prime `q`, a finite
complete graph with a `(q+1)`-edge-coloring whose vertices require exactly `q + 1`
monochromatic trees to cover; the same minimum for connected monochromatic subgraphs. -/
theorem readingRyser_balanced_corollary :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ (W : Type) (_ : Fintype W) (c : Sym2 W → Fin (q + 1)),
        MinCoverEq (IsMonoTree c) (q + 1) ∧ MinCoverEq (IsMonoConnected c) (q + 1) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Finite hypergraph: a vertex type `V : Type` with `Fintype V` and a `Finset` of edges, each
  a `Finset V`. Repeated edges are not represented (edges form a set).
* `r`-partite structure: `part : V → Fin r`, so the parts `V_i = part⁻¹(i)` are disjoint and
  their union is `V`. Parts may be empty, and isolated vertices (in no edge) are allowed, in
  the general definitions. "Every edge contains exactly one vertex from each part" is
  `∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i`; this makes every edge have exactly `r`
  vertices, so `r`-uniformity is implied.
* Vertex cover: a `Finset` of vertices meeting every edge. `τ(H)` and `ν(H)` are never
  defined as numbers via `sInf`/`sSup`/`Nat.find`; instead `τ(H) = t` is
  `IsLeast {|C| : C a cover} t` and `ν(H) = m` is `IsGreatest {|M| : M a matching} m`.
  Both extrema exist for finite hypergraphs (the full vertex set is a cover, the empty set
  is a matching, matchings have at most `|E|` edges), so no junk value arises.
* Ryser's inequality `τ(H) ≤ (r - 1) ν(H)` is computed in `ℤ` (no ℕ subtraction), for every
  `r ≥ 2`, as an implication from `τ(H) = t`, `ν(H) = m` to `t ≤ (r - 1) m`.
* Intersecting: the excerpts are cut off mid-definition ("every two distinct edges ...").
  I complete it in the standard way: at least one edge ("nonempty hypergraph" / "at least
  one edge") and every two distinct edges share a vertex. Intersecting case of Ryser:
  eq:ryser restricted to intersecting hypergraphs (where `ν(H) = 1`).
* Covering Theorem 1.1: `∃ s₀, ∀ prime s ≥ s₀ with s ≡ 2 (mod 3), ∃ n₀ ≥ 3, ∀ odd n ≥ n₀`,
  with `q = s^n`, a finite intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph with
  `τ(H) = q + 1`. "In particular": `¬ RyserConjectureIntersecting`.
* Balanced Theorem 1.1: `|V_i| = q + 1` for every part (cardinality of the `Finset` filter of
  the finite vertex type); "Every vertex belongs to an edge": `∀ v, ∃ e ∈ E, v ∈ e`.
  The abstract's "exactly `q+1` nonisolated vertices in each part" follows from these two.
* "Since `ν(H) = 1`, this gives counterexamples": this sentence is not in my excerpt of the
  balanced paper (the brief names it); I state it as: the hypergraphs of Theorem 1.1 also
  have `ν(H) = 1` and violate eq:ryser for `r = q + 1` (as `q + 1 > (q + 1 - 1) · 1`), and,
  separately, that Ryser's conjecture (also its intersecting case) is false.
* Edge-colorings: an `r`-edge-coloring of the finite simple complete graph on `W` is a
  function `c : Sym2 W → Fin r`; only values on non-diagonal pairs `s(u, v)`, `u ≠ v`,
  matter (each edge gets exactly one color). The color-`i` graph is `colorGraph c i`.
* Monochromatic tree with vertex set `S`: for some color `i`, a tree (Mathlib `IsTree`) on
  the vertex type `S` whose edges are edges of color `i` between vertices of `S`.
  Singletons are trees. Connected monochromatic subgraph: same with `Connected`. Maximal
  monochromatic component: `S` is the support of a connected component of some color graph
  (a vertex with no edge of that color is its own component).
* Minimum number of pieces covering the vertices: `IsLeast {m | ∃ m pieces whose vertex sets
  cover W} n` (overlaps allowed); the set is nonempty for finite `W` (singleton trees /
  components cover), so no `sInf` junk.
* Covering corollary: tied to the same `s₀`, `n₀(s)` as Theorem 1.1 by stating both
  conclusions together under one choice of constants; `r = s^n + 1`. The three variants
  (trees, connected monochromatic subgraphs, maximal monochromatic components) give the same
  minimum `r`.
* Balanced corollary: "finite complete graph" (the word "simple" is absent there; loops are
  irrelevant to vertex covers) with a `(q+1)`-edge-coloring; trees and connected
  monochromatic subgraphs (the excerpt does not mention maximal components there).
* All vertex types are in `Type`.
-/

-- ===== reader B: runs/2026-12-02T1228Z/O/ryser/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1228Z/O/ryser/C/reading.lean

/-!
Blind reading C of target O, family `ryser`: O108, counterexamples to Ryser's covering
conjecture (papers `covering.tex` and `balanced.tex`), including the monochromatic tree
cover corollaries.

Representation choices are listed in the comment block at the end of this file.
-/

namespace ReaderC

/-! ### Hypergraphs, covers, matchings -/

variable {α : Type} [DecidableEq α]

/-- The pairwise-disjointness of a family of edges. -/
def PairwiseDisj (M : Finset (Finset α)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- `H` (with edge set `E`) is `r`-partite and `r`-uniform with disjoint parts `V_1, …, V_r`
(indexed by `Fin r`): the parts are pairwise disjoint, every edge has exactly one vertex in each
part, and every edge lies in the union of the parts. Empty parts are allowed (then there are no
edges at all). Isolated vertices are allowed: a vertex of a part may lie in no edge. -/
def IsRPartite (r : ℕ) (parts : Fin r → Finset α) (E : Finset (Finset α)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
  (∀ e ∈ E, ∀ i, (e ∩ parts i).card = 1) ∧
  (∀ e ∈ E, e ⊆ Finset.univ.biUnion parts) ∧
  (∀ e ∈ E, e.card = r)

/-- A vertex cover of `E`, as a set of vertices, meets every edge. -/
def IsVertexCover (E : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ e ∈ E, (e ∩ C).Nonempty

/-- `τ(H) = t` with vertex set `V`: the minimum size of a vertex cover contained in `V` is `t`.
The statement says the minimum exists and equals `t`, so no junk value of a minimum is used. -/
def HasCoveringNumber (V : Finset α) (E : Finset (Finset α)) (t : ℕ) : Prop :=
  (∃ C ∈ V.powerset, IsVertexCover E C ∧ C.card = t) ∧
  ∀ C ∈ V.powerset, IsVertexCover E C → t ≤ C.card

/-- `ν(H) = n`: the maximum number of pairwise disjoint edges is `n`. The statement says the
maximum exists and equals `n`. -/
def HasMatchingNumber (E : Finset (Finset α)) (n : ℕ) : Prop :=
  (∃ M ∈ E.powerset, PairwiseDisj M ∧ M.card = n) ∧
  ∀ M ∈ E.powerset, PairwiseDisj M → M.card ≤ n

/-- A hypergraph with at least one edge is intersecting when every two distinct edges meet. -/
def IsIntersecting (E : Finset (Finset α)) : Prop :=
  E.Nonempty ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).Nonempty

/-- Ryser's covering conjecture for all `r ≥ 2`: `τ(H) ≤ (r - 1) ν(H)` for every
`r`-partite `r`-uniform hypergraph. The subtraction `r - 1` is harmless because `r ≥ 2`. -/
def RyserConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (r : ℕ), 2 ≤ r →
    ∀ (parts : Fin r → Finset α) (E : Finset (Finset α)) (τ ν : ℕ),
      IsRPartite r parts E →
      HasCoveringNumber (Finset.univ.biUnion parts) E τ →
      HasMatchingNumber E ν →
      τ ≤ (r - 1) * ν

/-- Ryser's covering conjecture in its intersecting case: the same inequality, restricted to
intersecting hypergraphs. -/
def RyserIntersectingConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (r : ℕ), 2 ≤ r →
    ∀ (parts : Fin r → Finset α) (E : Finset (Finset α)) (τ ν : ℕ),
      IsRPartite r parts E → IsIntersecting E →
      HasCoveringNumber (Finset.univ.biUnion parts) E τ →
      HasMatchingNumber E ν →
      τ ≤ (r - 1) * ν

/-! ### Covering paper (`covering.tex`), Theorem 1.1 and "In particular" -/

/-- Theorem 1.1 of the covering paper: there is `s_0` such that for every prime `s ≥ s_0`
with `s ≡ 2 (mod 3)` there is `n_0(s) ≥ 3` such that for every odd `n ≥ n_0(s)`, with
`q = s^n`, there is a finite intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph with
`τ(H) = q + 1`. -/
theorem reading_ryser_covering_thm11 :
    ∃ s0 : ℕ, ∀ s : ℕ, s.Prime → s0 ≤ s → s % 3 = 2 →
      ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, Odd n → n0 ≤ n →
        ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (s ^ n + 1) → Finset α)
          (E : Finset (Finset α)),
          IsRPartite (s ^ n + 1) parts E ∧ IsIntersecting E ∧
          HasCoveringNumber (Finset.univ.biUnion parts) E (s ^ n + 1) := sorry

/-- The "In particular" sentence of the covering paper: the intersecting case of Ryser's
covering conjecture is false. -/
theorem reading_ryser_covering_in_particular : ¬ RyserIntersectingConjecture := sorry

/-! ### Balanced paper (`balanced.tex`), Theorem 1.1 -/

/-- Theorem 1.1 of the balanced paper: there is `q_0` such that for every prime `q ≥ q_0` there
is a finite intersecting `(q+1)`-partite `(q+1)`-uniform hypergraph `H` with
`|V_1| = ⋯ = |V_{q+1}| = q + 1`, `τ(H) = q + 1`, and every vertex belongs to an edge. -/
theorem reading_ryser_balanced_thm11 :
    ∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (q + 1) → Finset α)
        (E : Finset (Finset α)),
        IsRPartite (q + 1) parts E ∧ IsIntersecting E ∧
        (∀ i, (parts i).card = q + 1) ∧
        HasCoveringNumber (Finset.univ.biUnion parts) E (q + 1) ∧
        ∀ v ∈ Finset.univ.biUnion parts, ∃ e ∈ E, v ∈ e := sorry

/-- The balanced paper's sentence "Since ν(H) = 1, this gives counterexamples": the balanced
hypergraphs have matching number one and covering number `q + 1 > (r-1) ν(H)`, so
Ryser's covering conjecture is false. -/
theorem reading_ryser_balanced_nu_one_counterexample :
    (∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (α : Type) (_ : DecidableEq α) (parts : Fin (q + 1) → Finset α)
        (E : Finset (Finset α)),
        IsRPartite (q + 1) parts E ∧ HasMatchingNumber E 1 ∧
        HasCoveringNumber (Finset.univ.biUnion parts) E (q + 1)) ∧
    ¬ RyserConjecture := sorry

/-! ### Monochromatic tree covers (corollaries of both papers) -/

/-- A colouring of the pairs of a finite vertex type `V` (the edges of the complete graph)
with `r` colours. Values on diagonal pairs `s(x, x)` are irrelevant. -/
abbrev Colouring (V : Type) (r : ℕ) : Type := Sym2 V → Fin r

/-- The colour-`i` graph of a colouring: `x` and `y` are adjacent when they are distinct and the
pair `{x, y}` has colour `i`. -/
def monoGraph {V : Type} {r : ℕ} (c : Colouring V r) (i : Fin r) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c s(x, y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `S` carries a monochromatic tree of colour `i`: a spanning tree of `S` using only edges of
colour `i`. A singleton `S` is a tree. -/
def MonoTreeP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ T : SimpleGraph S, T.IsTree ∧ ∀ x y : S, T.Adj x y → c s(x.val, y.val) = i

/-- `S` carries a connected monochromatic subgraph of colour `i`. -/
def MonoConnP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ T : SimpleGraph S, T.Connected ∧ ∀ x y : S, T.Adj x y → c s(x.val, y.val) = i

/-- `S` is a maximal monochromatic component of colour `i`: it is the vertex set of a connected
component of the colour-`i` graph. -/
def MonoComponentP {V : Type} {r : ℕ} (c : Colouring V r) (S : Finset V) (i : Fin r) : Prop :=
  ∃ v : V, ∀ w : V, w ∈ S ↔ (monoGraph c i).Reachable v w

/-- `m` monochromatic sets (of the kind given by `P`, each with its colour) cover `V`. -/
def IsCoverBy {V : Type} {r : ℕ} (P : Finset V → Fin r → Prop) (m : ℕ) : Prop :=
  ∃ (S : Fin m → Finset V) (col : Fin m → Fin r),
    (∀ k, P (S k) (col k)) ∧ ∀ v : V, ∃ k, v ∈ S k

/-- The minimum number of monochromatic sets of the kind given by `P` needed to cover `V` is
exactly `m`: a cover with `m` sets exists, and no cover has fewer. -/
def MinCoverIs {V : Type} {r : ℕ} (P : Finset V → Fin r → Prop) (m : ℕ) : Prop :=
  IsCoverBy P m ∧ ∀ m' : ℕ, IsCoverBy P m' → m ≤ m'

/-- Covering-paper corollary (monochromatic tree covers): for every prime `s ≥ s_0` with
`s ≡ 2 (mod 3)` and every odd `n ≥ n_0(s)`, with `r = s^n + 1`, there is a finite complete graph
with an `r`-edge-colouring whose minimum number of monochromatic trees covering the vertices is
exactly `r`. The same minimum holds for connected monochromatic subgraphs and for maximal
monochromatic components. -/
theorem reading_ryser_covering_corollary :
    ∃ s0 : ℕ, ∀ s : ℕ, s.Prime → s0 ≤ s → s % 3 = 2 →
      ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, Odd n → n0 ≤ n →
        ∃ (V : Type) (_ : Fintype V) (c : Colouring V (s ^ n + 1)),
          MinCoverIs (MonoTreeP c) (s ^ n + 1) ∧
          MinCoverIs (MonoConnP c) (s ^ n + 1) ∧
          MinCoverIs (MonoComponentP c) (s ^ n + 1) := sorry

/-- Balanced-paper corollary (monochromatic tree covers): for every sufficiently large prime
`q` there is a finite complete graph with a `(q+1)`-edge-colouring whose vertices require exactly
`q + 1` monochromatic trees to cover. The same minimum holds for connected monochromatic
subgraphs. -/
theorem reading_ryser_balanced_corollary :
    ∃ q0 : ℕ, ∀ q : ℕ, q.Prime → q0 ≤ q →
      ∃ (V : Type) (_ : Fintype V) (c : Colouring V (q + 1)),
        MinCoverIs (MonoTreeP c) (q + 1) ∧
        MinCoverIs (MonoConnP c) (q + 1) := sorry

/- Comment block: ambiguities and choices

* Hypergraph: a finite hypergraph is a finite set `E : Finset (Finset α)` of edges, with
  its vertex set given as a `Finset α` or as the union of the parts. Both are finite by
  construction. `α` ranges over all types, with `DecidableEq α`.
* `r`-partite `r`-uniform (`IsRPartite`): parts `V_1, …, V_r` indexed by `Fin r`, pairwise
  disjoint; each edge has exactly one vertex in each part; each edge lies in the union of the
  parts; each edge has `r` vertices (uniformity, which follows from the other clauses but is
  stated for clarity).
* Empty parts are allowed: an empty part forces `E` to be empty (exactly one vertex from the
  empty part is impossible), so no junk edge arises. Isolated vertices are allowed: a vertex
  of a part lying in no edge is permitted. The balanced paper's "exactly `q+1` nonisolated
  vertices" is not separately formalized beyond "every vertex belongs to an edge" in
  `reading_ryser_balanced_thm11`, which is the text's own statement.
* Vertex cover: a set `C` meeting every edge. `τ(H)` is the minimum size of a vertex cover
  contained in the vertex set. `HasCoveringNumber V E t` says the minimum exists and equals
  `t` (no junk value of `sInf` on an empty set and no use of `Nat.find`).
* Matching number: `HasMatchingNumber E n` says the maximum number of pairwise disjoint
  edges is `n`, with the maximum attained and bounding all others. The empty matching is
  pairwise disjoint, so the family of matchings is never empty, and no junk `sSup` is used.
* Intersecting: "a nonempty hypergraph is intersecting when every two distinct edges meet"
  (`IsIntersecting`, requiring `E.Nonempty`).
* Ryser's covering conjecture (eq:ryser): `τ(H) ≤ (r-1) ν(H)` for all `r ≥ 2`. It is
  quantified over all types `α` and all `r`-partite hypergraphs (`RyserConjecture`). The
  intersecting case is `RyserIntersectingConjecture`. The natural-number subtraction `r - 1` is
  harmless because `r ≥ 2`.
* Covering-paper Theorem 1.1: `s_0` and `n_0(s) ≥ 3` are existentially quantified in the
  order of the text. `q = s^n` is written as `s ^ n + 1` for `q + 1`. "Odd `n`" means
  `Odd n`. The hypergraph is given over a finite type `α` with parts `Fin (s^n+1)`.
* Balanced-paper Theorem 1.1: `q_0` is existential, `q` is prime, the parts all have
  cardinality `q + 1`, `τ(H) = q + 1`, and every vertex lies in an edge.
* "Since ν(H) = 1, this gives counterexamples": split into the matching-number statement with
  `HasMatchingNumber E 1` for the balanced hypergraphs and the conclusion `¬ RyserConjecture`.
  The text's inference is the arithmetic `q + 1 > (r - 1) · 1` with `r = q + 1`.
* Colourings: `Colouring V r` is `Sym2 V → Fin r`, so every pair, including diagonal pairs
  `s(x,x)`, receives a colour, but diagonal pairs are never edges of the graph, so this is
  harmless. The "finite simple complete graph" is the vertex type `V` with `Fintype V`, and
  its edges are all pairs of distinct vertices.
* Monochromatic trees: a monochromatic tree of colour `i` is a set `S` of vertices with a
  spanning tree of `S` (as `SimpleGraph S`, using `IsTree`) whose edges all have colour `i`.
  Singleton trees are allowed: a one-vertex `S` is a tree. Overlapping trees are allowed, since
  the cover is a family `Fin m → Finset V` whose sets need not be disjoint.
* Monochromatic tree cover number: `MinCoverIs P m` means a cover by `m` sets of kind `P`
  exists, and no cover has fewer. This is the "minimum number covering the vertices", with no
  junk value.
* Connected monochromatic subgraphs: `MonoConnP` uses `SimpleGraph.Connected` on `S`. A singleton
  is connected.
* Maximal monochromatic components: `MonoComponentP` says `S` is the vertex set of a connected
  component of the colour-`i` graph `monoGraph c i`. The text's "maximal monochromatic
  components" is read as these.
* Missing from the excerpts: the body of the covering and balanced papers (only the
  abstracts, the introductions and the theorems and corollaries are given), and the
  text's "Gyárfás's conjecture" discussion, which is not a theorem and is not formalized.
-/

end ReaderC
