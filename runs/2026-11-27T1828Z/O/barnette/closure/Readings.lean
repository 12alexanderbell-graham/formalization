import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of barnette, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-11-27T1828Z/O/barnette/A/reading.lean

/-!
# Reader A: Barnette's conjecture (O68), blind reading

Theorem 1.1: every finite simple undirected graph that is cubic, bipartite, planar and
3-vertex-connected has a Hamiltonian cycle. A `SimpleGraph V` is used only as the carrier of a
symmetric loopless adjacency relation; all graph properties are defined below from the text.
Planarity is defined topologically (a drawing in the plane `ℝ × ℝ` by points and simple arcs
meeting only at common endpoints), since Mathlib has no planarity notion.
-/

namespace ReaderA

variable {V : Type}

/-- Cubic: every vertex has degree three (exactly three neighbours). -/
def IsCubic (G : SimpleGraph V) : Prop :=
  ∀ v : V, Nat.card {w : V // G.Adj v w} = 3

/-- Bipartite: the vertices can be divided into two classes (`S` and its complement) with no
edge inside either class. -/
def IsBipartiteGraph (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)

/-- The graph obtained by deleting the vertex set `S` is connected: it has a vertex, and any
two remaining vertices are joined by a chain of edges avoiding `S`. -/
def ConnectedAfterDeleting (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ v, v ∉ S) ∧
  ∀ u v, u ∉ S → v ∉ S → Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) u v

/-- 3-vertex-connected: at least four vertices, and deleting any set of at most two vertices
leaves it connected. -/
def IsThreeVertexConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧ ∀ S : Finset V, S.card ≤ 2 → ConnectedAfterDeleting G (S : Set V)

/-- Planar: there is a drawing in the plane `ℝ × ℝ`: distinct points `pos v` for the vertices
and, for each edge `uv`, a simple arc (continuous injective path on `[0,1]`) from `pos u` to
`pos v` (the arc for `vu` is the same arc traversed backwards) that passes through no other
vertex point, such that the arcs of two different edges meet only at a common endpoint. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : V → V → unitInterval → ℝ × ℝ),
    Function.Injective pos ∧
    (∀ u v, G.Adj u v →
      Continuous (arc u v) ∧ Function.Injective (arc u v) ∧
      arc u v 0 = pos u ∧ arc u v 1 = pos v ∧
      (∀ t, arc v u t = arc u v (unitInterval.symm t)) ∧
      (∀ t w, arc u v t = pos w → w = u ∨ w = v)) ∧
    (∀ u v u' v', G.Adj u v → G.Adj u' v' → ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) →
      ∀ t t', arc u v t = arc u' v' t' →
        ∃ w, (w = u ∨ w = v) ∧ (w = u' ∨ w = v') ∧ arc u v t = pos w)

/-- Hamiltonian cycle: a cycle visiting every vertex exactly once, i.e. a cyclic listing
`c 0, …, c (n-1)` (`n ≥ 3`) of all vertices, each exactly once, with consecutive entries
(cyclically) adjacent. -/
def HasHamiltonianCycle (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Fin n → V, Function.Bijective c ∧
    ∀ i : Fin n, G.Adj (c i) (c (finRotate n i))

/-- Theorem 1.1. -/
theorem reading_theorem_1_1 :
    ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      IsCubic G → IsBipartiteGraph G → IsPlanar G → IsThreeVertexConnected G →
      HasHamiltonianCycle G := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES

1. "Finite simple undirected graph": a `SimpleGraph V` (symmetric loopless relation, used as
   carrier only) on a type `V : Type` with `Finite V`. No Mathlib graph property is used.

2. Cubic: "every vertex has degree three", degree = number of neighbours,
   `Nat.card {w // v ~ w} = 3` (genuine cardinality since `V` is finite; no junk).

3. Bipartite: as the text defines it, a division of the vertices into two classes with no edge
   inside either class. I allow one class to be empty (the text does not forbid it; for a
   cubic graph both classes are automatically nonempty).

4. 3-vertex-connected: literally "at least four vertices and deleting any set of at most two
   vertices leaves it connected". Deleted sets are `Finset`s of card `≤ 2` (includes the empty
   set, so the graph itself is connected). "Connected" for the remaining graph: nonempty and
   any two remaining vertices are joined by a walk through remaining vertices
   (`Relation.ReflTransGen` of adjacency restricted to the complement). With at least four
   vertices the remainder is never empty.

5. Planar: Mathlib has no planarity notion, so I wrote the classical topological definition:
   an injective placement of vertices in `ℝ × ℝ` (homeomorphic to ℝ², the topology being the
   product topology) and, for every adjacent ordered pair `(u,v)`, a continuous injective map
   `[0,1] → ℝ × ℝ` from `pos u` to `pos v`, with `arc v u` the reverse of `arc u v` (so each
   undirected edge has one arc), meeting no vertex point other than its two endpoints, and
   arcs of distinct undirected edges intersecting only in a common endpoint vertex. This is
   the standard "embeddable in the plane" definition (equivalently, in the sphere). A
   combinatorial definition (Kuratowski, rotation systems, Euler's formula) was not used.

6. Hamiltonian cycle: "visits every vertex exactly once": a bijection `c : Fin n → V` with
   `c i ~ c (i+1 mod n)`. I require `n ≥ 3` (a cycle in a simple graph has length at least 3);
   this is automatic under the hypotheses since `n = |V| ≥ 4`. Mathlib's
   `Walk.IsHamiltonianCycle` would be an equivalent alternative; I wrote my own per the brief.

7. No junk values: only `Nat.card` of finite types, no subtraction, division, or limits.
-/

-- ===== reader B: runs/2026-11-27T1828Z/O/barnette/B/reading.lean

namespace ReaderB

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Planarity, written from scratch (Mathlib has no usable notion): `G` has a crossing-free
drawing in the plane. Vertices go to distinct points `f v`. Each edge `s(u,v)` gets an arc
`arc e : [0,1] → plane`, continuous and injective, whose two endpoints are the images of the two
ends of the edge. Two different arcs meet only at endpoints (parameter `0` or `1` on both), and an arc
meets no vertex point except at its endpoints. (Endpoints coincide with vertex points; a shared endpoint
is allowed.) -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (f : V → Plane) (arc : Sym2 V → unitInterval → Plane),
    Function.Injective f ∧
    (∀ e ∈ G.edgeSet, Continuous (arc e) ∧ Function.Injective (arc e)) ∧
    (∀ u v, G.Adj u v → (arc s(u, v) 0 = f u ∧ arc s(u, v) 1 = f v) ∨
                         (arc s(u, v) 0 = f v ∧ arc s(u, v) 1 = f u)) ∧
    (∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' → ∀ s t : unitInterval,
        arc e s = arc e' t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
    (∀ e ∈ G.edgeSet, ∀ (s : unitInterval) (w : V), arc e s = f w → s = 0 ∨ s = 1)

/-- 3-vertex-connected: at least four vertices, and deleting any set of at most two vertices
leaves a connected graph (the remaining graph is nonempty since there are at least four vertices). -/
def IsThreeVertexConnected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card ≤ 2 → (G.induce ((S : Set V)ᶜ)).Connected

/-- Theorem 1.1 (Barnette's conjecture): every finite simple undirected graph that is cubic,
bipartite, planar and 3-vertex-connected has a Hamiltonian cycle. -/
theorem readingBarnette
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3)
    (hbip : G.Colorable 2)
    (hplanar : IsPlanar G)
    (hconn : IsThreeVertexConnected G) :
    ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle := sorry

end ReaderB

/-!
Ambiguities and choices.

* Graphs: `SimpleGraph V` with `V : Type` a `Fintype` (finite, loopless, undirected, no multi-edges
  by construction). Universe 0 only; no loss as the statement is invariant under relabelling.
* Cubic: Mathlib `IsRegularOfDegree 3`, i.e. every vertex has exactly three neighbours.
* Bipartite: `Colorable 2` (vertices split into two classes with no edge inside either class;
  one class may be empty, which cannot occur for a cubic graph with a vertex, and the empty graph
  is excluded by 3-connectivity anyway).
* Planar: no Mathlib notion, so `IsPlanar` above is a topological definition: a drawing in the
  plane with injective vertex placement and edges as simple arcs (continuous injective images of
  the unit interval) pairwise disjoint except at shared endpoints, and not passing through other
  vertex points. This is the classical definition. I did not use the Kuratowski criterion. The
  arc function is indexed by `Sym2 V`; values on non-edges are unconstrained and unused. The arc
  orientation is free (either endpoint order is allowed), hence one `Sym2` arc per edge.
* 3-vertex-connected: written by me as in the text: at least four vertices and every induced graph
  on the complement of a set of at most two vertices is connected. `Connected` in Mathlib includes
  nonemptiness, which holds as card is at least four.
* Hamiltonian cycle: Mathlib's `Walk.IsHamiltonianCycle` on a closed walk (a cycle visiting every
  vertex exactly once). It exists at some base vertex `v`.
* No junk values: no subtraction, division, sSup or integrals. Decidability instances are only
  needed for `IsRegularOfDegree` (neighbour finsets); they are arbitrary but unique up to equality
  as Prop-valued predicates are decidable subsingletons.
-/

-- ===== reader C: runs/2026-11-27T1828Z/O/barnette/C/reading.lean

/-!
Blind reading of target O, item O68: Barnette's conjecture (every finite simple
cubic bipartite planar 3-vertex-connected graph is Hamiltonian). Definitions are
written from the excerpt; the claim is `sorry`.
-/

open Set

namespace ReaderC

noncomputable section

/-- Cubic: every vertex has exactly three neighbours. -/
def IsCubicGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = 3

/-- Bipartite: vertices split into two classes with no edge inside a class,
given explicitly as a 2-colouring with no monochromatic edge. -/
def IsBipartiteGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

/-- Planar, as a topological embedding in the Euclidean plane: an injective vertex map f,
and for every ordered adjacent pair (u,v) an injective continuous arc γ u v on [0,1] from
f u to f v, with γ u v t = γ v u (1 - t), whose interior avoids all vertices, and such that
two distinct edges meet only at parameter values 0 or 1 (that is, at vertices). -/
def IsPlanarGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (f : V → EuclideanSpace ℝ (Fin 2))
    (γ : V → V → ℝ → EuclideanSpace ℝ (Fin 2)),
    Function.Injective f ∧
    (∀ u v, G.Adj u v →
      ContinuousOn (γ u v) (Icc (0 : ℝ) 1) ∧
      InjOn (γ u v) (Icc (0 : ℝ) 1) ∧
      γ u v 0 = f u ∧ γ u v 1 = f v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ u v t = γ v u (1 - t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : V, γ u v t ≠ f w)) ∧
    (∀ u v x y : V, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        γ u v s = γ x y t → s ∈ ({0, 1} : Set ℝ) ∧ t ∈ ({0, 1} : Set ℝ))

/-- 3-vertex-connected: at least four vertices, and deleting any set of at most two
vertices leaves the induced subgraph connected. -/
def IsThreeVertexConnected {V : Type} (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧
  ∀ S : Set V, S.encard ≤ 2 → (G.induce Sᶜ).Connected

/-- A Hamiltonian cycle: a closed walk that is a cycle and whose support, minus the
repeated final vertex, is a list without repetitions containing every vertex. -/
def HasHamiltonianCycle {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.support.tail.Nodup ∧ ∀ v : V, v ∈ p.support.tail

/-- Theorem 1.1 of the excerpt (Barnette's conjecture). -/
theorem reading_thm_1_1 :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      IsCubicGraph G → IsBipartiteGraph G → IsPlanarGraph G →
      IsThreeVertexConnected G → HasHamiltonianCycle G := by
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O68):

1. "Finite simple undirected graph": SimpleGraph V with V : Type and [Finite V]. Loops and
   multi-edges are excluded by the SimpleGraph structure.
2. Cubic: Nat.card (G.neighborSet v) = 3 for every v. Nat.card is the real neighbour count
   because the vertex type is finite.
3. Bipartite: written explicitly as a 2-colouring V -> Bool with no monochromatic edge,
   following "vertices can be divided into two classes with no edge inside either class".
   This is equivalent to G.Colorable 2 and avoids depending on Colorable's Nonempty form.
4. Planar: Mathlib has no planarity notion (only a mention in Coloring/Vertex.lean, not a
   definition), so I wrote one. A graph is planar iff it has an embedding in R^2 (here
   EuclideanSpace ℝ (Fin 2)) in which vertices map injectively to points and each edge is a
   continuous injective arc on [0,1] whose endpoints are the two vertices and whose interior
   avoids all vertices, and two distinct edges meet only at parameters 0 or 1 (i.e. at
   vertices). The orientation symmetry gamma u v t = gamma v u (1 - t) makes each edge's arc
   well-defined. This is the standard arc-embedding characterisation of planarity of a
   finite graph; a choice is that edges are arcs (not polygonal paths), which is the usual
   topological notion.
5. 3-vertex-connected: "at least four vertices" as 4 <= Nat.card V, and "deleting any set of
   at most two vertices leaves it connected": for every set S of vertices with encard <= 2,
   the induced subgraph on the complement Sᶜ is connected. encard is used so that the size
   bound is not subject to ncard's junk value 0 on infinite sets. The vertex set is finite
   anyway, so ncard would also be correct.
6. Hamiltonian cycle: a closed walk p : G.Walk a a that is a cycle (Walk.IsCycle) and whose
   support without its repeated final vertex (p.support.tail) is Nodup and contains every
   vertex; this avoids needing DecidableEq V for List.count. Mathlib's SimpleGraph.IsHamiltonian is stated with an "if the card is not 1"
   hypothesis and quantifies over all cycles, so I wrote the explicit version; for a graph
   with at least four vertices the two agree.
7. The theorem quantifies over all finite types V : Type (universe 0), which covers all finite
   simple graphs up to isomorphism. No division or sSup/iSup junk occurs.
8. The text states the conjecture as an equivalent theorem; the excerpt's Theorem 1.1 is the
   claim above (no further hypotheses such as connectedness are added, and none is in the
   text).
-/
