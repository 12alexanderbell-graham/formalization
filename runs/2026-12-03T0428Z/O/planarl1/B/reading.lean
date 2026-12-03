import Mathlib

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
