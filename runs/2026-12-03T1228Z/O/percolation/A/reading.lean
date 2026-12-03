import Mathlib

/-!
# Blind reading (reader A) of O145: critical percolation

Two papers.

* `cubic.tex`: nearest-neighbour Bernoulli bond and site percolation on `ℤ ^ 3` have no
  infinite open cluster at their respective critical parameters (Theorem `thm:main`, stated
  as two theorems), and the continuity of `θ` at `p_c` from the right.
* `quasitransitive.tex`: no infinite cluster at `p_c(G)` for infinite connected locally
  finite quasi-transitive graphs with `p_c(G) < 1` (Theorem `thm:main`, two forms), the
  joint gluing inequality (Theorem `thm:joint-gluing`), and the lattice corollary
  (Corollary `cor:lattices`).

Probability: a configuration is a function from the index type (edges or vertices) to `Bool`
(`true` = open). The law `P_p` is `Measure.infinitePi` of Bernoulli measures on `Bool`
(`ProbabilityTheory.bernoulliMeasure`), one per index. Parameters live in `unitInterval`, so no Bernoulli
measure is ever built at a parameter outside the unit interval.
-/

namespace ReaderA

open MeasureTheory Filter Topology

/-! ## Common infrastructure -/

/-- Bernoulli law on `Bool` with `P(true) = p` (`true` means open). -/
noncomputable def bernoulliBool (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

instance (p : unitInterval) : IsProbabilityMeasure (bernoulliBool p) := by
  unfold bernoulliBool; infer_instance

/-- Independent product law on `ι → Bool`, index `i` open with probability `p i`. -/
noncomputable def productLaw {ι : Type*} (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi (fun i => bernoulliBool (p i))

/-- The infimum of a subset of `[0,1]`, taken in `ℝ`, lies in `[0,1]`
(for the empty set `sInf ∅ = 0`; this case does not occur below, see the notes). -/
theorem sInf_mem_unitInterval (S : Set ℝ) (hS : S ⊆ unitInterval) :
    sInf S ∈ unitInterval := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]; exact unitInterval.zero_mem
  · refine ⟨le_csInf h (fun x hx => (hS hx).1), ?_⟩
    obtain ⟨x, hx⟩ := h
    exact (csInf_le ⟨0, fun y hy => (hS hy).1⟩ hx).trans (hS hx).2

/-- The critical parameter `inf {p ∈ [0,1] : P_p(event) > 0}` attached to a family of event
probabilities `θ : [0,1] → [0,∞]`, as a real number. -/
noncomputable def critReal (θ : unitInterval → ENNReal) : ℝ :=
  sInf {p : ℝ | ∃ hp : p ∈ unitInterval, 0 < θ ⟨p, hp⟩}

theorem critReal_mem (θ : unitInterval → ENNReal) : critReal θ ∈ unitInterval :=
  sInf_mem_unitInterval _ (fun _ ⟨hp, _⟩ => hp)

/-- The critical parameter as an element of `[0,1]`. -/
noncomputable def crit (θ : unitInterval → ENNReal) : unitInterval :=
  ⟨critReal θ, critReal_mem θ⟩

/-- Nearest-neighbour graph on `ℤ^d`: `x ∼ y` iff `∑ i, |x i - y i| = 1`. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∑ i, |x i - y i| = 1
  symm := ⟨fun x y (h : ∑ i, |x i - y i| = 1) => show ∑ i, |y i - x i| = 1 by
    rw [← h]; exact Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)⟩
  loopless := ⟨fun x (h : ∑ i, |x i - x i| = 1) => by simp at h⟩

/-! ## Paper 1: `cubic.tex` -/

section Cubic

/-- Vertices of `ℤ^3`. -/
abbrev Z3 := Fin 3 → ℤ

/-- The nearest-neighbour cubic lattice. -/
abbrev cubic : SimpleGraph Z3 := latticeGraph 3

/-- Edge set of the cubic lattice, as a type (index type of bond configurations). -/
abbrev CubicEdge := ↥(cubic.edgeSet)

/-! ### Bond percolation -/

/-- Bond model: `x` and `y` are joined by an open path (a walk all of whose edges are open;
a walk of zero edges joins `x` to itself). -/
def bondConn (ω : CubicEdge → Bool) (x y : Z3) : Prop :=
  ∃ w : cubic.Walk x y, ∀ e (he : e ∈ w.edges), ω ⟨e, w.edges_subset_edgeSet he⟩ = true

/-- Open cluster of `x` in the bond model. -/
def bondCluster (ω : CubicEdge → Bool) (x : Z3) : Set Z3 :=
  {y | bondConn ω x y}

/-- `P_p` for bond percolation on `ℤ^3`. -/
noncomputable def bondLaw (p : unitInterval) : Measure (CubicEdge → Bool) :=
  productLaw (fun _ => p)

/-- `θ(p) = P_p(0 belongs to an infinite open cluster)`, bond model. -/
noncomputable def bondTheta (p : unitInterval) : ENNReal :=
  bondLaw p {ω | (bondCluster ω 0).Infinite}

/-- Bond critical parameter `p_c = inf {p ∈ [0,1] : θ(p) > 0}`. -/
noncomputable def bondPc : unitInterval := crit bondTheta

/-- Theorem `thm:main` (cubic.tex), bond part: almost surely no infinite open cluster at the
bond critical parameter. -/
theorem reading_cubic_thm_main_bond :
    ∀ᵐ ω ∂(bondLaw bondPc), ∀ x : Z3, (bondCluster ω x).Finite := sorry

/-- Continuity consequence, bond model: `θ(p) → 0` as `p ↓ p_c` (within `[0,1]`). -/
theorem reading_cubic_continuity_bond :
    Tendsto bondTheta (𝓝[>] bondPc) (𝓝 0) := sorry

/-! ### Site percolation -/

/-- Site model: `x` and `y` are joined by an open path, every vertex of which (endpoints
included) is open; a walk of zero edges at `x` requires `x` open. -/
def siteConn (ω : Z3 → Bool) (x y : Z3) : Prop :=
  ∃ w : cubic.Walk x y, ∀ v ∈ w.support, ω v = true

/-- Open cluster of `x` in the site model (empty if `x` is closed). -/
def siteCluster (ω : Z3 → Bool) (x : Z3) : Set Z3 :=
  {y | siteConn ω x y}

/-- `P_p` for site percolation on `ℤ^3`. -/
noncomputable def siteLaw (p : unitInterval) : Measure (Z3 → Bool) :=
  productLaw (fun _ => p)

/-- `θ(p) = P_p(0 belongs to an infinite open cluster)`, site model. -/
noncomputable def siteTheta (p : unitInterval) : ENNReal :=
  siteLaw p {ω | (siteCluster ω 0).Infinite}

/-- Site critical parameter. -/
noncomputable def sitePc : unitInterval := crit siteTheta

/-- Theorem `thm:main` (cubic.tex), site part. -/
theorem reading_cubic_thm_main_site :
    ∀ᵐ ω ∂(siteLaw sitePc), ∀ x : Z3, (siteCluster ω x).Finite := sorry

/-- Continuity consequence, site model. -/
theorem reading_cubic_continuity_site :
    Tendsto siteTheta (𝓝[>] sitePc) (𝓝 0) := sorry

end Cubic

/-! ## Paper 2: `quasitransitive.tex` -/

section QuasiTransitive

/-- An undirected multigraph: each edge has an unordered pair of endpoints
(parallel edges and loops allowed). -/
structure MultiGraph (V : Type*) (E : Type*) where
  ends : E → Sym2 V

namespace MultiGraph

variable {V : Type*} {E : Type*} (G : MultiGraph V E)

/-- Adjacency: some edge joins `x` and `y`. -/
def Adj (x y : V) : Prop := ∃ e, G.ends e = s(x, y)

/-- Open adjacency in configuration `ω`. -/
def OpenAdj (ω : E → Bool) (x y : V) : Prop := ∃ e, G.ends e = s(x, y) ∧ ω e = true

/-- `x ↔ y`: a finite open path (possibly of length zero) joins `x` to `y`. -/
def OpenConn (ω : E → Bool) (x y : V) : Prop := Relation.ReflTransGen (G.OpenAdj ω) x y

/-- `x ↔ A`: the cluster of `x` meets `A`. -/
def OpenConnSet (ω : E → Bool) (x : V) (A : Set V) : Prop := ∃ y ∈ A, G.OpenConn ω x y

/-- Open cluster `C_x`. -/
def cluster (ω : E → Bool) (x : V) : Set V := {y | G.OpenConn ω x y}

/-- Connected: any two vertices are joined by a finite path. -/
def Connected : Prop := ∀ x y : V, Relation.ReflTransGen G.Adj x y

/-- Locally finite: every vertex lies on finitely many edges. -/
def LocallyFinite : Prop := ∀ v : V, {e : E | v ∈ G.ends e}.Finite

/-- An automorphism: bijections of vertices and edges respecting endpoints. -/
structure Aut where
  vmap : V ≃ V
  emap : E ≃ E
  ends_emap : ∀ e, G.ends (emap e) = Sym2.map vmap (G.ends e)

/-- Quasi-transitive: the automorphism group has finitely many orbits on vertices, i.e.
some finite set of vertices meets every orbit. -/
def QuasiTransitive : Prop :=
  ∃ S : Finset V, ∀ v : V, ∃ s ∈ S, ∃ a : G.Aut, a.vmap s = v

/-- `P_p`: every edge open independently with probability `p`. -/
noncomputable def law (_G : MultiGraph V E) (p : unitInterval) : Measure (E → Bool) :=
  productLaw (fun _ : E => p)

/-- The event "there is an infinite open cluster". -/
def InfClusterEvent : Set (E → Bool) := {ω | ∃ x : V, (G.cluster ω x).Infinite}

/-- `p ↦ P_p(there is an infinite open cluster)`. -/
noncomputable def percProb (p : unitInterval) : ENNReal := G.law p G.InfClusterEvent

/-- `p_c(G) = inf {p ∈ [0,1] : P_p(there is an infinite open cluster) > 0}`. -/
noncomputable def pc : unitInterval := crit G.percProb

end MultiGraph

/-- Theorem `thm:main` (quasitransitive.tex), first form. -/
theorem reading_qt_thm_main {V : Type*} {E : Type*} (G : MultiGraph V E) [Infinite V]
    (hconn : G.Connected) (hlf : G.LocallyFinite) (hqt : G.QuasiTransitive)
    (hpc : (G.pc : ℝ) < 1) :
    G.law G.pc G.InfClusterEvent = 0 := sorry

/-- Theorem `thm:main` (quasitransitive.tex), second form: `P_{p_c}(|C_x| = ∞) = 0` for every
vertex `x`. -/
theorem reading_qt_thm_main_vertex {V : Type*} {E : Type*} (G : MultiGraph V E) [Infinite V]
    (hconn : G.Connected) (hlf : G.LocallyFinite) (hqt : G.QuasiTransitive)
    (hpc : (G.pc : ℝ) < 1) :
    ∀ x : V, G.law G.pc {ω | (G.cluster ω x).Infinite} = 0 := sorry

/-- Theorem `thm:joint-gluing` (quasitransitive.tex): countable multigraph, independent edge
probabilities `p_e ∈ [0,1]`, vertex `o`, nonempty `A`, arbitrary `T`. -/
theorem reading_qt_joint_gluing {V : Type*} {E : Type*} [Countable V] [Countable E]
    (G : MultiGraph V E) (p : E → unitInterval) (o : V) (A T : Set V) (hA : A.Nonempty) :
    productLaw p {ω | G.OpenConnSet ω o A ∧ G.OpenConnSet ω o T} ≥
      productLaw p {ω | G.OpenConnSet ω o A} *
        ⨅ a ∈ A, productLaw p {ω | G.OpenConnSet ω a T} := sorry

/-- Theorem `thm:joint-gluing`, last sentence: for finite `A` the infimum is attained. -/
theorem reading_qt_joint_gluing_min {V : Type*} {E : Type*} [Countable V] [Countable E]
    (G : MultiGraph V E) (p : E → unitInterval) (A T : Set V) (hA : A.Nonempty)
    (hAfin : A.Finite) :
    ∃ a₀ ∈ A, productLaw p {ω | G.OpenConnSet ω a₀ T} =
      ⨅ a ∈ A, productLaw p {ω | G.OpenConnSet ω a T} := sorry

/-- `ℤ^d` with nearest-neighbour edges, as a multigraph whose edges are those of
`latticeGraph d`. -/
def latticeMG (d : ℕ) : MultiGraph (Fin d → ℤ) ↥((latticeGraph d).edgeSet) :=
  ⟨Subtype.val⟩

/-- Corollary `cor:lattices` (quasitransitive.tex): for every `d ≥ 2`, almost surely no
infinite cluster at the critical probability of `ℤ^d`. -/
theorem reading_qt_cor_lattices (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂((latticeMG d).law (latticeMG d).pc),
      ∀ x : Fin d → ℤ, ((latticeMG d).cluster ω x).Finite := sorry

end QuasiTransitive

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

Common

1. Product measure. `P_p = Measure.infinitePi (fun _ => bernoulliBool p)` on `ι → Bool`
   with the product σ-algebra, `bernoulliBool p = bernoulliMeasure true false p`
   (Mathlib's `p • δ_true + (1 - p) • δ_false`; `true` = open, probability `p`). Parameters are elements of `unitInterval = [0,1]`, so no
   Bernoulli measure is built outside `[0,1]` (no clamping junk). The `IsProbabilityMeasure`
   instance for each factor is provided, so `infinitePi` is the genuine product (its
   definition falls back to `0` only without that instance).
2. Measurability. The events (`0` in an infinite cluster, existence of an infinite cluster,
   `o ↔ A`, ...) are not assumed measurable; `μ s` is Mathlib's outer measure for arbitrary
   `s`, and "almost surely" is `∀ᵐ`, which for an arbitrary set means "contained in a
   measurable null set". With countably many edges/vertices all these events are measurable
   (countable unions/intersections of cylinder events), so outer measure equals measure on
   them; the statements are therefore the intended ones. No measurability hypothesis is added.
3. `p_c` is `sInf` in `ℝ` of `{p ∈ [0,1] : P_p(event) > 0}`, exactly as printed
   (`critReal`). It is proved (no sorry) to lie in `[0,1]` for any family of events, and then
   packaged as an element of `unitInterval` (`crit`) to build `P_{p_c}`. The set is nonempty
   (at `p = 1` every bond/site is open and the cluster of any vertex of an infinite connected
   graph is infinite; for `ℤ^3` this is `p = 1` too), and bounded below by `0`, so `sInf` is the
   true infimum and not the junk value `sInf ∅ = 0`. Nonemptiness is not proved here.
4. Open paths are walks (`SimpleGraph.Walk`, resp. `ReflTransGen`); the existence of an open
   walk is equivalent to the existence of an open self-avoiding path. Walks/paths of zero
   edges are allowed as printed: in the bond model `x ↔ x` always; in the site model `x ↔ x`
   iff `x` is open.
5. "Infinite open cluster": a cluster which is an infinite set (`Set.Infinite`), so no
   cardinality junk. "Almost surely no infinite open cluster" is
   `∀ᵐ ω, ∀ x, (cluster ω x).Finite`. "`|C_x| = ∞`" is `(cluster ω x).Infinite`.

cubic.tex

6. `ℤ^3` is `Fin 3 → ℤ`; nearest-neighbour adjacency is `∑ |x_i - y_i| = 1`. Bond index type
   is the edge set of this simple graph; site index type is `ℤ^3`.
7. `θ(p) = P_p(0 belongs to an infinite open cluster)` is `P_p(C_0 infinite)`; in the site
   model `C_0` is empty when `0` is closed, so "0 belongs to" is automatic.
8. `p_c` is defined separately for bond and site, each with its own `θ`.
9. Continuity: "θ(p) tends to zero as p ↓ p_c" is `Tendsto θ (𝓝[>] p_c) (𝓝 0)` on
   `unitInterval`, i.e. `p` approaches `p_c` from above inside `[0,1]`; the value is in
   `ENNReal` (a probability). Stated for both models ("the model under consideration").
   If `p_c = 1` the filter is trivial; it is not (but that is not claimed here).
10. The finite comparison inequality of the excerpt is not requested and not stated.

quasitransitive.tex

11. Graph model: multigraph (`MultiGraph V E` with `ends : E → Sym2 V`), because the text of
    `thm:main` says "undirected graph", the proof says the reduction "permits us to work with a
    simple graph" (so the theorem's class is wider than simple graphs), and Bernoulli bond
    percolation retains *edges*, so parallel edges matter for `p_c`. Loops allowed (harmless).
    Simple graphs are the special case `E = edgeSet`.
12. Automorphisms of a multigraph: pairs (vertex bijection, edge bijection) commuting with
    `ends`. "Finitely many orbits on vertices" is stated as: a finite set `S` of vertices
    meets every orbit (equivalent, since orbits of a group partition `V`).
13. Locally finite: each vertex lies on finitely many edges (so finitely many parallel edges
    too). Connected: the reflexive-transitive closure of adjacency is total. Infinite:
    `[Infinite V]`. No countability is assumed in `thm:main` (it follows from connected and
    locally finite).
14. `thm:main` is given in both printed forms, as separate theorems, each with all hypotheses.
    `P_{p_c}(event) = 0` (not `∀ᵐ`) is used there because it is printed that way.
15. `thm:joint-gluing`: `[Countable V] [Countable E]`, independent edge probabilities
    `p : E → [0,1]`, law `productLaw p`. Probabilities and the infimum are in `ENNReal`; the
    infimum is over the nonempty set `A` (so not the junk `⊤` of an empty `iInf`). `x ↔ S` is
    "some vertex of `S` is in `C_x`" (`OpenConnSet`); for `T = ∅` the right event is empty.
    The remark "for finite A the infimum is a minimum" is stated separately.
16. `cor:lattices`: `ℤ^d` is the multigraph whose edge type is the edge set of the
    nearest-neighbour simple graph; `p_c(ℤ^d)` is that of the second paper. "In particular this
    holds on ℤ^3" is the instance `d = 3` and is not stated separately.
-/
