import Mathlib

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
