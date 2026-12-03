import Mathlib

/-!
# Blind reading A of O134 (bounded-distortion embeddings of planar and bounded-treewidth
graph metrics into real `L₁`)

Definitions are written from the two introduction excerpts only. Graphs are Mathlib simple
graphs on a finite vertex type, edge lengths are a function on `Sym2 V` that is positive on
edges, planarity is a drawing in the plane with arcs, and the target is Mathlib's `Lp ℝ 1 μ`.
-/

open MeasureTheory

universe u

namespace ReaderA
namespace PlanarL1

variable {V : Type u}

/-! ### Graph metrics -/

/-- Edge lengths: strictly positive on every edge (values off the edge set are irrelevant). -/
def PositiveLengths (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 < ℓ e

/-- Total length of a walk: the sum of the lengths of its edges (with repetition). -/
def walkLength (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) {u v : V} (w : G.Walk u v) : ℝ :=
  (w.edges.map ℓ).sum

/-- Shortest-path distance `d_{G,ℓ}(u, v)`: infimum of walk lengths over walks from `u` to `v`.
For connected `G` the index type is nonempty and, for positive `ℓ`, all values are `≥ 0`, so
this real `iInf` is a genuine infimum (indeed a minimum, attained by a path). -/
noncomputable def graphDist (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (u v : V) : ℝ :=
  ⨅ w : G.Walk u v, walkLength G ℓ w

/-! ### Planarity -/

/-- A planar drawing: distinct points for the vertices, and for each edge a continuous injective
arc `[0,1] → ℝ²` joining the images of its endpoints, whose interior avoids every vertex point
and every point of every other edge's arc. -/
structure PlanarDrawing (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  pos_injective : Function.Injective pos
  arc : G.edgeSet → unitInterval → ℝ × ℝ
  arc_continuous : ∀ e, Continuous (arc e)
  arc_injective : ∀ e, Function.Injective (arc e)
  arc_ends : ∀ e : G.edgeSet, (e : Sym2 V).map pos = s(arc e 0, arc e 1)
  interior_avoids_vertices :
    ∀ (e : G.edgeSet) (t : unitInterval), t ≠ 0 → t ≠ 1 → ∀ x : V, arc e t ≠ pos x
  interiors_disjoint :
    ∀ e e' : G.edgeSet, e ≠ e' →
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∀ t' : unitInterval, arc e t ≠ arc e' t'

/-- `G` is planar if it has a planar drawing. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  Nonempty (PlanarDrawing G)

/-! ### Embeddings into real `L₁` -/

/-- The graph metric embeds into some real `L₁(Ω, F, μ)` with
`d ≤ ‖f x - f y‖₁ ≤ C d` (the rescaling of the excerpt is already absorbed). -/
def EmbedsInL1With (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
    ∀ x y : V, graphDist G ℓ x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * graphDist G ℓ x y

/-- Same, with target the finite-dimensional `ℓ₁^n = (ℝⁿ, Σ |·|)`, norm written out. -/
def EmbedsInEll1With (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (F : V → Fin n → ℝ), ∀ x y : V,
    graphDist G ℓ x y ≤ ∑ i, |F x i - F y i| ∧
      ∑ i, |F x i - F y i| ≤ C * graphDist G ℓ x y

/-! ### Tree decompositions and minors -/

/-- A tree decomposition of `G`: a finite tree `T` on an index type `ι` and bags
`B t ⊆ V` (finite sets) covering `V`, covering every edge, and such that for every vertex the
bags containing it induce a connected subtree of `T`. -/
structure TreeDecomposition (G : SimpleGraph V) where
  ι : Type
  finite_ι : Finite ι
  T : SimpleGraph ι
  isTree : T.IsTree
  bag : ι → Finset V
  cover : ∀ v : V, ∃ t, v ∈ bag t
  edge_mem : ∀ u v : V, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  subtree : ∀ v : V, (T.induce {t | v ∈ bag t}).Connected

/-- `G` admits a tree decomposition with bags of cardinality at most `k`. -/
def HasDecompositionWithBags (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : TreeDecomposition G, ∀ t, (D.bag t).card ≤ k

/-- `H` is a minor of `G`: there are branch sets `φ a ⊆ V`, pairwise disjoint, each inducing a
connected (hence nonempty) subgraph of `G`, with a `G`-edge between `φ a` and `φ b` whenever
`a b` is an edge of `H`. -/
def IsMinor {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ φ : W → Set V,
    (∀ a, (G.induce (φ a)).Connected) ∧
    (∀ a b, a ≠ b → Disjoint (φ a) (φ b)) ∧
    ∀ a b, H.Adj a b → ∃ x ∈ φ a, ∃ y ∈ φ b, G.Adj x y

/-! ### The claims -/

/-- Planar theorem: one finite constant `C ≥ 1` for every finite connected planar graph and
every strictly positive edge-length function. -/
theorem reading_planar :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected → IsPlanar G →
        ∀ ℓ : Sym2 V → ℝ, PositiveLengths G ℓ → EmbedsInL1With G ℓ C := sorry

/-- Bounded-treewidth theorem: for every `k ≥ 2` a finite `C_k ≥ 1` for every finite connected
graph admitting a tree decomposition with bags of size at most `k` and every
`ℓ : E → (0, ∞)`. -/
theorem reading_treewidth (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        HasDecompositionWithBags G k →
        ∀ ℓ : Sym2 V → ℝ, PositiveLengths G ℓ → EmbedsInL1With G ℓ C := sorry

/-- Remark: in the bounded-treewidth theorem the target can be a finite-dimensional real
`ℓ₁` space (with the same kind of constant `C_k`). -/
theorem reading_treewidth_finite_dim (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        HasDecompositionWithBags G k →
        ∀ ℓ : Sym2 V → ℝ, PositiveLengths G ℓ → EmbedsInEll1With G ℓ C := sorry

/-- Consequence via the excluded-planar-minor theorem: for every finite planar graph `H` there
is a constant for all finite connected graphs excluding `H` as a minor. -/
theorem reading_excluded_planar_minor {W : Type} [Finite W] (H : SimpleGraph W)
    (hH : IsPlanar H) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected → ¬ IsMinor H G →
        ∀ ℓ : Sym2 V → ℝ, PositiveLengths G ℓ → EmbedsInL1With G ℓ C := sorry

end PlanarL1
end ReaderA

/-
Ambiguities and choices (reader A).

1. Graphs. "Finite connected undirected graph" is a `SimpleGraph V` with `[Finite V]` and
   `G.Connected` (which includes `V` nonempty). Multigraphs/loops are not modelled: for
   shortest-path metrics a loop never helps and among parallel edges only the shortest one
   matters, so nothing is lost for the metric statements. Universe: `V : Type u` for an
   arbitrary universe `u` (the theorems are universe polymorphic, the constant does not
   depend on `u` within each instance).

2. Edge lengths: `ℓ : Sym2 V → ℝ` with `0 < ℓ e` for `e ∈ G.edgeSet`; values on non-edges are
   never used (walks only traverse edges). This is the same as `ℓ : E → (0, ∞)`.

3. Shortest-path metric and junk: `graphDist` is a real `iInf` over all walks. Junk would
   arise if the index type were empty (gives `0`) or the family unbounded below. Under
   `G.Connected` every pair has a walk, and under `PositiveLengths` every walk length is a sum
   of positive reals, hence `≥ 0`; so the infimum is genuine. It is attained (any walk
   contains a path of no larger length and there are finitely many paths), it is positive for
   `u ≠ v`, and it is zero only on the diagonal. Every theorem assumes both hypotheses.

4. Planarity. Defined by a drawing: injective vertex positions in `ℝ × ℝ`; for each edge one
   continuous injective arc on `unitInterval` whose endpoints are the two vertex points
   (`Sym2.map pos e = s(arc e 0, arc e 1)`); interiors of arcs avoid all vertex points and
   all points of other arcs. This is the usual topological definition of a planar graph
   (equivalent, by Kuratowski/Wagner and Fáry, to excluding `K₅`, `K₃,₃` minors and to
   straight-line drawings); I chose drawings because they are the textbook definition and
   need no minor machinery.

5. `L₁`: Mathlib's `MeasureTheory.Lp ℝ 1 μ` over some measurable space `Ω : Type` and
   measure `μ` (existentially chosen, `Type 0`, which is the strongest choice). The norm is
   the `L₁` norm. "Distortion at most C after multiplication by a positive scalar" is stated,
   as in both theorems, directly as `d ≤ ‖f x - f y‖₁ ≤ C d` (any positive rescaling can be
   absorbed into `f`).

6. Constants: "finite universal constant C ≥ 1" is `∃ C : ℝ, 1 ≤ C ∧ ∀ …`, so `C` is
   chosen before the graph and the lengths. For treewidth, `C_k` is chosen after `k ≥ 2`
   (with `k : ℕ`) and before the graph, decomposition and lengths.

7. Tree decompositions: finite index type `ι : Type` with a `SimpleGraph` on it that is
   `IsTree` (connected, acyclic; so `ι` is nonempty); bags are `Finset V`, so their
   cardinality is honest (`Finset.card`, no `ncard` junk). "Bags containing a fixed vertex
   induce a connected subtree" is `(T.induce {t | v ∈ bag t}).Connected`, which requires that
   set to be nonempty (already implied by covering). The hypothesis bounds bag cardinality by
   `k`, i.e. width at most `k - 1` (that subtraction appears only in this comment). Using
   `ι : Type` rather than an arbitrary universe loses nothing, since a finite tree can be
   relabelled by `Fin n`. The "independence of the number of vertices, depth and edge-length
   ratios" sentence is the order of quantifiers (constant before graph).

8. Finite-dimensional `ℓ₁`: `F : V → (Fin n → ℝ)` with the `ℓ₁` norm written out as
   `Σ_i |F x i - F y i|` (Mathlib's norm on `Fin n → ℝ` is the sup norm, so I avoid it). I
   read "the target can be taken to be" as: the same theorem holds with this target and some
   constant `C_k ≥ 1` (not necessarily literally the same `C_k`, but stated with its own
   existential constant in the same position). I did not state the analogous remark for the
   planar theorem since the planar excerpt does not make it.

9. Minors: branch-set definition (`IsMinor`), the standard one. The excluded-planar-minor
   consequence is stated for every finite planar `H` on `W : Type`; the constant may depend
   on `H`. The general Gupta–Newman–Rabinovich–Sinclair conjecture for every proper
   minor-closed family is only mentioned in the excerpts as context and is not stated.

10. Junk-value audit: no `ℕ` subtraction, no division, no `sInf`/`sSup`; the only infimum is
    `graphDist`, guarded as in item 3; no `ncard`/`Nat.card`.
-/
