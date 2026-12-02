import Mathlib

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
