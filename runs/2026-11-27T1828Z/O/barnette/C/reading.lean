import Mathlib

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
