import Mathlib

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
