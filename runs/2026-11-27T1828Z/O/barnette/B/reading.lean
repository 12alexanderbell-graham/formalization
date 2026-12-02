import Mathlib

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
