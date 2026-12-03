import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory

namespace ReaderB

/-! ## O134 L1 embeddings of planar and bounded-treewidth graphs, reader B -/

section Metric

variable {V : Type} (G : SimpleGraph V)

/-- Total length of a walk: sum of the edge lengths along it (with repetition). -/
def walkLen (ℓ : Sym2 V → ℝ) {x y : V} (p : G.Walk x y) : ℝ := (p.edges.map ℓ).sum

/-- `d` is the shortest-path metric of `(G, ℓ)`: for all `x y`, some walk from `x` to `y` has
length exactly `d x y` and no walk is shorter. -/
def IsShortestPathMetric (ℓ : Sym2 V → ℝ) (d : V → V → ℝ) : Prop :=
  ∀ x y, (∃ p : G.Walk x y, walkLen G ℓ p = d x y) ∧ ∀ p : G.Walk x y, d x y ≤ walkLen G ℓ p

end Metric

/-- Existence of the shortest-path metric (so the relational spec is not vacuous). -/
theorem reading_shortest_path_exists {V : Type} [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) : ∃ d, IsShortestPathMetric G ℓ d := sorry

/-- A drawing of `G` in the plane: injective vertex positions, and for each edge an arc (a
set `A e`, the image of a continuous injective path `[0,1] → ℝ²` joining the endpoint
positions), arcs of distinct edges meet exactly in the images of common endpoints, and an arc
meets the vertex positions exactly in its own endpoints. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (A : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))),
    Function.Injective p ∧
    (∀ u v, G.Adj u v → ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
        γ 0 = p u ∧ γ 1 = p v ∧ γ '' Set.Icc 0 1 = A s(u, v)) ∧
    (∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
        A e ∩ A e' = p '' {x | x ∈ e ∧ x ∈ e'}) ∧
    (∀ e ∈ G.edgeSet, A e ∩ Set.range p = p '' {x | x ∈ e})

/-- `H` is a minor of `G`: disjoint nonempty connected branch sets, adjacent whenever the
corresponding vertices of `H` are. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

/-- A tree decomposition with bags (finsets) of cardinality at most `k`. -/
def HasTreeDecomp {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧ (∀ v, ∃ t, v ∈ B t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v, (T.induce {t | v ∈ B t}).Connected) ∧ ∀ t, (B t).card ≤ k

/-- Embeds with distortion data `C`: a map into a real `L₁` space with `d ≤ ‖f x - f y‖₁ ≤ C d`. -/
def EmbedsL1 {V : Type} (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
    ∀ x y, d x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * d x y

/-- Same, with target the finite-dimensional `ℓ₁^n`. -/
def EmbedsFinL1 {V : Type} (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (f : V → PiLp 1 (fun _ : Fin n => ℝ)),
    ∀ x y, d x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * d x y

/-- Planar theorem. -/
theorem reading_planar :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected → IsPlanar G →
      ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
        ∀ d, IsShortestPathMetric G ℓ d → EmbedsL1 d C := sorry

/-- Bounded-treewidth theorem (bags of size at most `k`). -/
theorem reading_treewidth (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
      HasTreeDecomp G k →
      ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
        ∀ d, IsShortestPathMetric G ℓ d → EmbedsL1 d C := sorry

/-- The remark: the target may be finite-dimensional `ℓ₁`. -/
theorem reading_treewidth_finite_dim (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
      HasTreeDecomp G k →
      ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
        ∀ d, IsShortestPathMetric G ℓ d → EmbedsFinL1 d C := sorry

/-- Excluded planar minor consequence: for a fixed finite planar `H` there is a uniform `C`
for connected graphs with no `H` minor. -/
theorem reading_excluded_planar_minor (W : Type) [Finite W] (H : SimpleGraph W)
    (hH : IsPlanar H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
      ¬ IsMinor H G →
      ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
        ∀ d, IsShortestPathMetric G ℓ d → EmbedsL1 d C := sorry

/-!
Ambiguities and choices.

* Graph: Mathlib `SimpleGraph V` on a `Finite` vertex type `V : Type` (universe 0), so no loops or
  parallel edges. The excerpt says "undirected graph"; parallel edges can be replaced by the
  shortest one and loops dropped without changing the metric or minors/planarity/treewidth
  class, but a multigraph is not literally covered. Connected: `G.Connected` (which also forces
  `V` nonempty).
* Edge lengths: `ℓ : Sym2 V → ℝ` with `0 < ℓ e` only required on `G.edgeSet` (values off the edge
  set are irrelevant); equivalent to `ℓ : E → (0,∞)`.
* Shortest-path metric, no `sInf`: relational `IsShortestPathMetric G ℓ d`: for each `x y` a walk
  attains `d x y` and every walk is at least `d x y`. Walk length `walkLen` is the sum of `ℓ`
  over `p.edges` (repeated edges counted repeatedly; the minimum over walks equals the
  minimum over paths since lengths are positive). `reading_shortest_path_exists` records
  that `d` exists (so quantifying over such `d` is not vacuous); `d` is then unique.
* The embedding is quantified over every `d` meeting the spec, rather than over a defined `d`.
* `L₁` space: `Lp ℝ 1 μ` over some `Ω : Type` with `MeasurableSpace` and `Measure`, norm `‖f x - f y‖`
  (the `L¹` norm of the difference). `Ω` is in universe 0 (the excerpt says "some measure
  space"; for finite `V`, universe 0 is not a loss, since `ℓ₁^n` is one). No `σ`-finiteness
  assumed. `d ≤ ‖f x - f y‖ ≤ C d` is the excerpt's inequality, with `C` a real number
  (so finite), `1 ≤ C`.
* Planarity: via a drawing in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), the usual topological definition:
  injective vertex placement, each edge an arc (continuous injective image of `[0,1]`) joining the
  two endpoints, arcs of distinct edges meeting only in common endpoints, and arcs not passing
  through other vertices. I chose it over Kuratowski/Wagner because it is the definition, not a
  theorem, and `IsMinor` already exists here but Kuratowski's subdivisions would need more
  machinery. Orientation: for adjacent `u v`, the path goes `p u` to `p v`; both orders are
  required, so the arc set `A s(u,v)` is shared. A drawing with a loop-free simple graph is
  what is asked.
* Minors: `IsMinor H G` by branch sets: each `B w` is nonempty and induces a connected
  subgraph (`Connected` includes nonempty), branch sets pairwise disjoint, every edge of `H`
  gives an edge of `G` between branch sets. Equivalent to the usual contraction/deletion definition.
  The excluded-planar-minor consequence is stated for fixed finite simple planar `H` as a
  hypothesis; the Robertson-Seymour theorem is what links it to bounded treewidth and is not
  restated, the statement is the one the excerpt claims. `C` depends on `H` (chosen after `H`).
* Tree decomposition: `ι` a finite type with `T.IsTree`, bags `B : ι → Finset V`
  (Finset, so `card` is honest, not `Nat.card`/`ncard` of a possibly infinite set), covering
  every vertex, containing both ends of every edge, and for each `v` the nodes `{t | v ∈ B t}`
  induce a connected subgraph of `T` (`Connected` includes nonemptiness, already implied by the
  cover condition). Bag size at most `k` (cardinality, as the excerpt insists); width is not used.
  `k ≥ 2` as hypothesis. `ι : Type` in universe 0.
* The remark "the target can be taken to be a finite-dimensional real `ℓ₁` space" is stated only for
  the treewidth theorem, with `PiLp 1 (fun _ : Fin n => ℝ)` (norm = sum of absolute values) and the
  same `C`. Planar theorem's remark not stated. Whether `C` in the remark should stay the same
  `C_k` is my reading; it is stated as existence of some `C` for each `k`.
* Real `L₁` with the `Lp` quotient (a.e. classes): `‖f x - f y‖` is the honest `L¹` distance.
* No decimal or fraction appears in the module doc.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
# Reader C, target O134: L₁ embeddings of planar and bounded-treewidth graph metrics

Reading of `planarl1/sources/planar.tex` and `planarl1/sources/treewidth.tex`. Statements
only; every proof is `sorry`.
-/

noncomputable section

namespace ReaderC

open MeasureTheory
open scoped unitInterval

/-! ### Graph metrics

A graph is a Mathlib `SimpleGraph V` on a finite vertex type, with edge lengths
`ℓ : Sym2 V → ℝ` (only values on edges matter). The metric is the infimum over walks of
the sum of the lengths of the edges traversed. -/

/-- Total length of a walk: the sum of `ℓ` over its edges (with multiplicity). -/
def walkLen {V : Type} {G : SimpleGraph V} (ℓ : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map ℓ).sum

/-- Shortest-path distance `d_G(u, v) = inf over walks from u to v of walkLen`. Junk values are
excluded by the hypotheses of the theorems: `G.Connected` makes the index type nonempty, and
positivity of `ℓ` on edges bounds `walkLen` below by `0`. -/
def graphDist {V : Type} (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (u v : V) : ℝ :=
  ⨅ p : G.Walk u v, walkLen ℓ p

/-- Planarity, as a drawing in the plane `ℝ × ℝ` (with the product topology): an injective
vertex placement `pos` and, for each adjacent pair `u v`, an arc `arc u v : [0,1] → ℝ²` from
`pos u` to `pos v`, injective and continuous; the arc `v u` has the same image; the arc
avoids every vertex other than its endpoints; and two arcs of distinct edges meet only at a
common endpoint. This is the usual topological notion of a plane embedding. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : V → V → (unitInterval → ℝ × ℝ)),
    Function.Injective pos ∧
    (∀ u v, G.Adj u v →
      Continuous (arc u v) ∧ Function.Injective (arc u v) ∧
        arc u v 0 = pos u ∧ arc u v 1 = pos v) ∧
    (∀ u v, G.Adj u v → Set.range (arc u v) = Set.range (arc v u)) ∧
    (∀ u v, G.Adj u v → ∀ (t : unitInterval) (w : V), arc u v t = pos w → w = u ∨ w = v) ∧
    (∀ u v u' v', G.Adj u v → G.Adj u' v' → Sym2.mk (u, v) ≠ Sym2.mk (u', v') →
      ∀ (t t' : unitInterval), arc u v t = arc u' v' t' →
        ∃ w : V, (w = u ∨ w = v) ∧ (w = u' ∨ w = v') ∧ arc u v t = pos w)

/-- `H` is a minor of `G`: there are nonempty, pairwise disjoint, connected branch sets
`B w ⊆ V(G)` such that for each edge `w w'` of `H`, some edge of `G` joins `B w` and `B w'`. -/
def IsMinorOf {V W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧
    (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y)

/-- Tree decompositions with bags of cardinality at most `k` (the bag cardinality, not the
width). A finite tree `T` on index type `N` with bags `bag t : Finset V` such that every vertex
lies in a bag, every edge of `G` has both endpoints in a bag, and for each vertex the bags
containing it induce a connected subtree. -/
def HasBagsOfSize {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (N : Type) (_ : Finite N) (T : SimpleGraph N) (bag : N → Finset V),
    T.IsTree ∧
    (∀ v : V, ∃ t, v ∈ bag t) ∧
    (∀ u v : V, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v : V, (T.induce {t | v ∈ bag t}).Connected) ∧
    (∀ t, (bag t).card ≤ k)

/-- An L₁ embedding with distortion at most `C`, without rescaling: there is a real `L₁`
space `L₁(Ω, μ)` and a map `F : V → L₁` with `d ≤ ‖F u - F v‖₁ ≤ C d`. -/
def EmbedsL1 {V : Type} (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : V → Lp ℝ 1 μ),
    ∀ u v : V,
      graphDist G ℓ u v ≤ ‖F u - F v‖ ∧ ‖F u - F v‖ ≤ C * graphDist G ℓ u v

/-- The same, with a finite-dimensional real `ℓ₁` target `ℓ₁ⁿ`. -/
def EmbedsFinL1 {V : Type} (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (F : V → PiLp 1 (fun _ : Fin n => ℝ)),
    ∀ u v : V,
      graphDist G ℓ u v ≤ ‖F u - F v‖ ∧ ‖F u - F v‖ ≤ C * graphDist G ℓ u v

/-! ### Theorems -/

/-- Planar theorem: one finite `C ≥ 1` for every finite connected planar graph and every
positive edge length. -/
theorem reading_planar : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ),
      G.Connected → IsPlanar G → (∀ e ∈ G.edgeSet, 0 < ℓ e) → EmbedsL1 G ℓ C := sorry

/-- Bounded-treewidth theorem: for every `k ≥ 2` a constant `C_k ≥ 1` such that every finite
connected graph with a tree decomposition with bags of size at most `k` and every positive
edge length embeds into an L₁ space with distortion at most `C_k`. -/
theorem reading_treewidth : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ),
      G.Connected → HasBagsOfSize G k → (∀ e ∈ G.edgeSet, 0 < ℓ e) → EmbedsL1 G ℓ C := sorry

/-- Remark in the treewidth excerpt: the target can be taken to be a finite-dimensional real
`ℓ₁` space, with the same constant. -/
theorem reading_treewidth_finite_dimensional : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ),
      G.Connected → HasBagsOfSize G k → (∀ e ∈ G.edgeSet, 0 < ℓ e) → EmbedsFinL1 G ℓ C := sorry

/-- Excluded-planar-minor consequence (via the Robertson–Seymour theorem cited by the
excerpt): for every fixed planar graph `H`, there is `C ≥ 1` such that every finite connected
graph `G` with no `H` minor, with every positive edge length, embeds into an L₁ space with
distortion at most `C`. -/
theorem reading_excluded_planar_minor : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    IsPlanar H → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ),
      G.Connected → ¬ IsMinorOf H G → (∀ e ∈ G.edgeSet, 0 < ℓ e) → EmbedsL1 G ℓ C := sorry

end ReaderC

end

/-
## Ambiguities and choices (Reader C, O134)

1. Graph and metric: `SimpleGraph V` on a finite type `V` with `Fintype V`, and lengths
   `ℓ : Sym2 V → ℝ`. The excerpt's `ℓ : E → (0, ∞)` is written as a positivity hypothesis
   on `G.edgeSet`. Values of `ℓ` off the edge set are irrelevant to the statements.
2. Junk values in `graphDist`: `⨅ p : G.Walk u v, walkLen ℓ p` is the infimum over
   walks, which is the shortest-path distance. The index type is nonempty iff `u` and `v` are
   connected, which is assumed. The values are bounded below by `0` since edges have positive
   lengths, so the real infimum is not junk. Walks are finite, so the infimum is over finite
   walks. A non-minimal walk does not matter because the infimum handles it.
3. Planarity: Mathlib has no planar graphs. `IsPlanar` is a topological plane drawing in
   `ℝ × ℝ`: injective vertex placement, arcs that are continuous and injective with
   endpoints at the vertex positions, arcs that avoid other vertices, and arcs of distinct
   edges that meet only at a common endpoint. It is the usual notion (planar iff it has a
   plane drawing with arcs, equivalently with straight segments). It is stated for `ℝ × ℝ`,
   which is homeomorphic to the plane, so the usual sphere/plane distinction does not arise.
   The arc for each direction `(u, v)` is given separately, with `arc v u` required to have
   the same image as `arc u v` (orientation is not fixed).
4. Minors: Mathlib (this version) has no minor relation for simple graphs, so `IsMinorOf`
   is defined by branch sets: nonempty, pairwise disjoint, connected (induced subgraph
   connected), with an edge of `G` between the branch sets of each edge of `H`. This is
   the standard minor definition. The excluded-planar-minor consequence is written with it.
   The theorem `reading_excluded_planar_minor` is stated; I did not prove or use the
   Robertson–Seymour theorem, which the excerpt cites.
5. L₁ target: `Lp ℝ 1 μ` (Mathlib's `L¹` over a measure space `(Ω, μ)`), with `Ω : Type` and
   a `MeasurableSpace` instance. The `f : V → L₁` is the map, with the inequality
   `d ≤ ‖f x - f y‖₁ ≤ C d` for all `x, y`. The excerpt's theorem has no rescaling, so the
   same. The distance `d` is `graphDist`, which is positive for distinct vertices (edges have
   positive length), so the lower bound is meaningful.
6. Finite-dimensional ℓ₁ target: `PiLp 1 (fun _ : Fin n => ℝ)` is ℓ₁ⁿ (norm `∑ |x_i|`) in
   Mathlib. `EmbedsFinL1` quantifies over `n`. The theorem `reading_treewidth_finite_dimensional`
   is the remark, with the same constant `C_k`.
7. Tree decompositions: `T : SimpleGraph N` is a tree (`IsTree`) on a finite type `N`, with bags
   `bag t : Finset V`. The covering condition, the edge condition, and the connected-subtree
   condition (`T.induce {t | v ∈ bag t}` connected, which includes nonemptiness) are as in the
   excerpt. Bag size is `(bag t).card ≤ k`, using bag cardinality, not width. The excerpt's
   width is `k - 1`, and `k` here is the bag bound as the excerpt says.
8. Index type of the decomposition: `N : Type` (universe 0), and `V : Type` in each theorem.
   Universe-0 restriction: graphs on types of higher universes are not quantified over.
9. Constants: `∃ C : ℝ, 1 ≤ C ∧ …` gives a finite real constant. The excerpt's `C_k ≥ 1`
   for each `k ≥ 2` is `reading_treewidth`, with the `∀ k` outside the `∃ C`, so `C` depends on
   `k` and not on `G` or `ℓ`.
10. Edges: `Sym2.mk (u, v)` is the unordered edge `{u, v}`. `G.edgeSet` membership is the
    edge-set condition in each hypothesis.
11. The planar theorem: `C` is uniform in `G` and `ℓ`, since `C` is chosen before `V`, `G`,
    and `ℓ`. `EmbedsL1` with `C` fixed is the bound `d ≤ ‖f x - f y‖ ≤ C d`.
-/

end WrapC
