import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

/-!
Blind reading B of the two critical-percolation papers (cubic lattice; quasi-transitive graphs).
Probability: product Bernoulli measures via `Measure.infinitePi`; events are plain sets, measured by the
(outer) measure, with separate theorems recording their measurability.
See the comment block at the end of the file for every ambiguity and choice.
-/

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped ENNReal

namespace ReaderB

/-- Bernoulli(`p`) on `Bool`; `true` means open. -/
noncomputable def bern (p : I) : Measure Bool := bernoulliMeasure true false p

section SimpleGraphModel

variable {V : Type} (G : SimpleGraph V)

/-- Bond configurations: a state in `{open, closed}` for each edge of `G` (`true` = open). -/
abbrev BondConfig := G.edgeSet → Bool

/-- Site configurations: a state for each vertex. -/
abbrev SiteConfig := V → Bool

/-- Product Bernoulli bond measure `P_p`: edges independent, open with probability `p`. -/
noncomputable def bondMeasure (p : I) : Measure (BondConfig G) :=
  Measure.infinitePi (fun _ : G.edgeSet => bern p)

/-- Product Bernoulli site measure. -/
noncomputable def siteMeasure (_G : SimpleGraph V) (p : I) : Measure (SiteConfig (V := V)) :=
  Measure.infinitePi (fun _ : V => bern p)

variable {G}

/-- the edge `e` (a `Sym2`) is an edge of `G` and is open in `ω`. -/
def IsOpenEdge (ω : BondConfig G) (e : Sym2 V) : Prop := ∃ h : e ∈ G.edgeSet, ω ⟨e, h⟩ = true

/-- bond open path from `x` to `y`: a walk (finite, possibly of length zero) all of whose edges are open. -/
def BondConn (ω : BondConfig G) (x y : V) : Prop :=
  ∃ w : G.Walk x y, ∀ e ∈ w.edges, IsOpenEdge ω e

/-- site open path: a walk every vertex of which (endpoints included) is open. -/
def SiteConn (ω : SiteConfig (V := V)) (x y : V) : Prop :=
  ∃ w : G.Walk x y, ∀ v ∈ w.support, ω v = true

/-- open bond cluster `C_x`. -/
def bondCluster (ω : BondConfig G) (x : V) : Set V := {y | BondConn ω x y}

/-- open site cluster of `x` (empty if `x` is closed: a zero-edge path needs `x` open). -/
def siteCluster (G : SimpleGraph V) (ω : SiteConfig (V := V)) (x : V) : Set V :=
  {y | @SiteConn V G ω x y}

variable (G)

/-- event: `x` belongs to an infinite open bond cluster. -/
def bondInfAt (x : V) : Set (BondConfig G) := {ω | (bondCluster ω x).Infinite}
/-- event: there is an infinite open bond cluster. -/
def bondInfAny : Set (BondConfig G) := {ω | ∃ x, (bondCluster ω x).Infinite}
/-- event: `x` belongs to an infinite open site cluster. -/
def siteInfAt (x : V) : Set (SiteConfig (V := V)) := {ω | (siteCluster G ω x).Infinite}
/-- event: there is an infinite open site cluster. -/
def siteInfAny : Set (SiteConfig (V := V)) := {ω | ∃ x, (siteCluster G ω x).Infinite}

/-- the parameters at which `θ > 0`; subsets of `[0,1]` (the type `I`). -/
def pcSetBondAt (x : V) : Set I := {p | 0 < bondMeasure G p (bondInfAt G x)}
def pcSetBondAny : Set I := {p | 0 < bondMeasure G p (bondInfAny G)}
def pcSetSiteAt (x : V) : Set I := {p | 0 < siteMeasure G p (siteInfAt G x)}
def pcSetSiteAny : Set I := {p | 0 < siteMeasure G p (siteInfAny G)}

/-- `p_c` as printed: the infimum, taken in the complete lattice `I = [0,1]`. -/
noncomputable def pcBondAt (x : V) : I := sInf (pcSetBondAt G x)
noncomputable def pcBondAny : I := sInf (pcSetBondAny G)
noncomputable def pcSiteAt (x : V) : I := sInf (pcSetSiteAt G x)
noncomputable def pcSiteAny : I := sInf (pcSetSiteAny G)

/-- `θ(p) = P_p(x belongs to an infinite open cluster)` (probability measure, so `toReal` is safe). -/
noncomputable def thetaBond (x : V) (p : I) : ℝ := (bondMeasure G p (bondInfAt G x)).toReal
noncomputable def thetaSite (x : V) (p : I) : ℝ := (siteMeasure G p (siteInfAt G x)).toReal

/-- The set defining `p_c` is nonempty for infinite connected `G` (all edges open at `p = 1`),
so `sInf` is a genuine infimum. -/
theorem readingBondSetNonempty [Infinite V] (hG : G.Connected) (x : V) :
    (pcSetBondAt G x).Nonempty ∧ (pcSetBondAny G).Nonempty := sorry

theorem readingSiteSetNonempty [Infinite V] (hG : G.Connected) (x : V) :
    (pcSetSiteAt G x).Nonempty ∧ (pcSetSiteAny G).Nonempty := sorry

/-- The `sInf`s really are greatest lower bounds (follows from nonemptiness). -/
theorem readingPcIsGLB [Infinite V] (hG : G.Connected) (x : V) :
    IsGLB (pcSetBondAt G x) (pcBondAt G x) ∧ IsGLB (pcSetBondAny G) (pcBondAny G) ∧
    IsGLB (pcSetSiteAt G x) (pcSiteAt G x) ∧ IsGLB (pcSetSiteAny G) (pcSiteAny G) := sorry

/-- Measurability of the events (countable vertex set). -/
theorem readingEventsMeasurable [Countable V] (x : V) :
    MeasurableSet (bondInfAt G x) ∧ MeasurableSet (bondInfAny G) ∧
    MeasurableSet (siteInfAt G x) ∧ MeasurableSet (siteInfAny G) := sorry

end SimpleGraphModel

/-! ## Z^d -/

/-- nearest-neighbour graph on `ℤ^d`: `x ~ y` iff `y = x ± e_i` for some coordinate `i`. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  SimpleGraph.fromRel (fun x y => ∃ i, y = x + Pi.single i 1)

/-- the cubic lattice `ℤ^3`. -/
abbrev Z3 : SimpleGraph (Fin 3 → ℤ) := latticeGraph 3

/-! ### cubic.tex -/

/-- Theorem thm:main, bond: no infinite open cluster almost surely at the bond `p_c`
(`p_c` defined by the origin, as printed). -/
theorem readingCubicBond :
    bondMeasure Z3 (pcBondAt Z3 0) (bondInfAny Z3) = 0 := sorry

/-- Theorem thm:main, site. -/
theorem readingCubicSite :
    siteMeasure Z3 (pcSiteAt Z3 0) (siteInfAny Z3) = 0 := sorry

/-- the same also with the origin only (a consequence, `bondInfAt ⊆ bondInfAny`). -/
theorem readingCubicBondOrigin :
    bondMeasure Z3 (pcBondAt Z3 0) (bondInfAt Z3 0) = 0 := sorry

theorem readingCubicSiteOrigin :
    siteMeasure Z3 (pcSiteAt Z3 0) (siteInfAt Z3 0) = 0 := sorry

/-- "By translation invariance and a countable union ..., the same threshold is obtained by asking
for the existence of any infinite cluster." -/
theorem readingCubicSameThreshold :
    pcBondAt Z3 0 = pcBondAny Z3 ∧ pcSiteAt Z3 0 = pcSiteAny Z3 := sorry

/-- continuity consequence: `θ(p) → 0` as `p ↓ p_c` (bond). -/
theorem readingCubicBondContinuity :
    Tendsto (fun p : I => thetaBond Z3 0 p) (𝓝[>] (pcBondAt Z3 0)) (𝓝 0) := sorry

/-- continuity consequence (site). -/
theorem readingCubicSiteContinuity :
    Tendsto (fun p : I => thetaSite Z3 0 p) (𝓝[>] (pcSiteAt Z3 0)) (𝓝 0) := sorry

/-! ### quasitransitive.tex -/

section QT

variable {V : Type} (G : SimpleGraph V)

/-- the automorphism orbit of a vertex. -/
def orbitOf (x : V) : Set V := {y | ∃ φ : G ≃g G, φ x = y}

/-- quasi-transitive: finitely many orbits of `Aut(G)` on vertices. -/
def QuasiTransitive : Prop := (Set.range (orbitOf G)).Finite

/-- locally finite: every vertex has finitely many neighbours. -/
def LocFinite : Prop := ∀ x, (G.neighborSet x).Finite

/-- Theorem thm:main, "no infinite cluster" form (the event is `∃ x, |C_x| = ∞`). -/
theorem readingQTMain [Infinite V] (hconn : G.Connected) (hlf : LocFinite G)
    (hqt : QuasiTransitive G) (hpc : pcBondAny G < 1) :
    bondMeasure G (pcBondAny G) (bondInfAny G) = 0 := sorry

/-- Theorem thm:main, "equivalently" form: for every vertex `x`, `P_{p_c}(|C_x| = ∞) = 0`. -/
theorem readingQTMainVertex [Infinite V] (hconn : G.Connected) (hlf : LocFinite G)
    (hqt : QuasiTransitive G) (hpc : pcBondAny G < 1) (x : V) :
    bondMeasure G (pcBondAny G) (bondInfAt G x) = 0 := sorry

/-- Corollary cor:lattices: `ℤ^d`, `d ≥ 2` (no `p_c < 1` hypothesis: it is part of the corollary). -/
theorem readingLattices (d : ℕ) (hd : 2 ≤ d) :
    bondMeasure (latticeGraph d) (pcBondAny (latticeGraph d)) (bondInfAny (latticeGraph d)) = 0 :=
  sorry

/-- the lattice is infinite, connected, locally finite, quasi-transitive (used by the corollary). -/
theorem readingLatticeHypotheses (d : ℕ) (hd : 2 ≤ d) :
    Infinite (Fin d → ℤ) ∧ (latticeGraph d).Connected ∧ LocFinite (latticeGraph d) ∧
      QuasiTransitive (latticeGraph d) ∧ pcBondAny (latticeGraph d) < 1 := sorry

end QT

/-! ### Joint gluing (multigraphs, parallel edges allowed) -/

/-- A countable multigraph: edges `E` with endpoints in `Sym2 V` (parallel edges: two edges with the same
`ends`; loops: `ends e = s(v,v)`). -/
structure MultiGraph (V E : Type) where
  ends : E → Sym2 V

/-- connection by a finite open path of edges: `MReach M ω x y`; zero edges allowed. -/
inductive MReach {V E : Type} (M : MultiGraph V E) (ω : E → Bool) (x : V) : V → Prop
  | refl : MReach M ω x x
  | step {u v : V} (e : E) : ω e = true → M.ends e = s(u, v) → MReach M ω x u → MReach M ω x v

/-- the product measure with independent edge probabilities `p_e ∈ [0,1]`. -/
noncomputable def edgeMeasure {E : Type} (pe : E → I) : Measure (E → Bool) :=
  Measure.infinitePi (fun e => bern (pe e))

/-- `o ↔ A`: `o` is joined by an open path to some vertex of `A`. -/
def ConnTo {V E : Type} (M : MultiGraph V E) (o : V) (A : Set V) : Set (E → Bool) :=
  {ω | ∃ a ∈ A, MReach M ω o a}

/-- Theorem thm:joint-gluing, inequality (eq:joint-gluing). The infimum is in `[0,∞]`. -/
theorem readingJointGluing {V E : Type} [Countable V] [Countable E] (M : MultiGraph V E)
    (pe : E → I) (o : V) (A T : Set V) (hA : A.Nonempty) :
    edgeMeasure pe (ConnTo M o A) * ⨅ a ∈ A, edgeMeasure pe (ConnTo M a T)
      ≤ edgeMeasure pe (ConnTo M o A ∩ ConnTo M o T) := sorry

/-- "For finite `A`, the infimum is a minimum." -/
theorem readingJointGluingMin {V E : Type} [Countable V] [Countable E] (M : MultiGraph V E)
    (pe : E → I) (T : Set V) (A : Set V) (hA : A.Nonempty) (hfin : A.Finite) :
    ∃ a ∈ A, (⨅ a' ∈ A, edgeMeasure pe (ConnTo M a' T)) = edgeMeasure pe (ConnTo M a T) := sorry

/-- measurability of the connection events (countable setting). -/
theorem readingConnMeasurable {V E : Type} [Countable V] [Countable E] (M : MultiGraph V E)
    (o : V) (A : Set V) : MeasurableSet (ConnTo M o A) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (blind reader B).

Probability space.  Open/closed is `Bool` (true = open). Bernoulli(p) is Mathlib's `bernoulliMeasure true false p`
(mass p at `true`, 1-p at `false`), with p : unitInterval = [0,1] (so no junk `1 - p` for p outside [0,1]).
The product measure over a possibly infinite index type is `Measure.infinitePi` (Mathlib.Probability.ProductMeasure),
on `Π i, Bool` with the product sigma-algebra. For bond percolation the index type is the subtype `G.edgeSet` of
`Sym2 V` (unordered pairs, so one coordinate per edge; for the simple graph, an edge is an unordered pair);
for site percolation it is `V`. (infinitePi is defined by `if` on all measures being probability measures: they are,
as bernoulliMeasure with p ∈ [0,1] is a probability measure.)

Measurability.  All events (bondInfAt, bondInfAny, siteInfAt, siteInfAny, ConnTo) are plain `Set`s of configurations
and are measured by the measure, which for a non-measurable set means the outer measure. The statements of the main
theorems hold for the outer measure; to make sure nothing is hiding there, the measurability of each event (for
countable V, resp. countable V and E) is recorded in readingEventsMeasurable / readingConnMeasurable (as `sorry` claims, not in the
papers verbatim: the papers do not say). Connected locally finite graphs are countable; theorem statements about QT graphs do not assume
`Countable V` since it follows; the measure is still well defined without it.
For the gluing theorem I assume `[Countable V] [Countable E]` as printed ("countably many vertices and edges").

Paths.  Bond (simple graph): `SimpleGraph.Walk` from x to y, every edge in `w.edges` open (`IsOpenEdge`), walks of length
zero allowed ("paths" are walks, finite, repeated vertices allowed; the existence of a walk is equivalent to the existence of
a path).  Site: a walk all of whose vertices `w.support` (endpoints included) are open; a zero-edge walk requires `ω x = true`,
as printed ("for sites its single vertex must be open"); so the site cluster of a closed vertex is empty, the bond cluster of
any vertex contains the vertex.  Multigraph: an inductive predicate `MReach` (finite sequences of open edges, zero edges allowed,
loops harmless, parallel edges are distinct elements of E with the same `ends`).

Open cluster of the origin: `bondCluster ω 0 = {y | BondConn ω 0 y}`; infinite: `Set.Infinite` (not `Set.ncard`/`Nat.card`: no junk).
|C_x| = ∞ is `(bondCluster ω x).Infinite`.

p_c.  As printed, `p_c = inf {p ∈ [0,1] : P_p(...) > 0}`.  I take the `sInf` in the complete lattice `I = [0,1]`; the set is nonempty
for infinite connected graphs (at p = 1 all edges, respectively all sites, are open so the cluster is all of V, infinite),
recorded in readingBondSetNonempty / readingSiteSetNonempty, so the printed `inf` is a genuine infimum (and not the junk value
`sInf ∅ = ⊤ = 1` in I); readingPcIsGLB states `IsGLB`.  Positivity `0 < measure` is in ENNReal; no toReal there.
The cubic paper defines p_c by "0 belongs to an infinite open cluster" (`pcBondAt Z3 0`), the QT paper by "there is an infinite open
cluster" (`pcBondAny`).  I follow each as printed, and state the claim of the cubic paper that the two thresholds agree
(readingCubicSameThreshold).  The bond and site thresholds are separate definitions (`pcBond…`, `pcSite…`).
θ(p) uses `ENNReal.toReal` of a probability, finite, so no ⊤ junk.
"P_{pc}": the measure at the parameter `pcBondAt Z3 0 : I`.

Z^3: vertices `Fin 3 → ℤ`; nearest-neighbour graph is `SimpleGraph.fromRel (y = x + e_i)` i.e. x ~ y iff they differ by ±1 in exactly one
coordinate. The cubic theorem is stated for `Z3 = latticeGraph 3` and the origin `0 : Fin 3 → ℤ`.

Theorem thm:main (cubic) is stated as the event "∃ infinite cluster" having probability 0 ("almost surely no infinite open cluster");
I also give the weaker origin-only versions (readingCubic…Origin) as the cluster of the origin is what is used in the continuity
paragraph.  Continuity: "θ(p) tends to zero as p ↓ p_c": `Tendsto θ (𝓝[>] p_c) (𝓝 0)`, in I with θ real-valued;
filter nhdsWithin the right-open set; if p_c = 1 the filter is ⊥ (trivially true) but p_c < 1 holds for Z^3 (not asserted separately in
the cubic text; the QT paper's corollary proves p_c(Z^d) < 1, in readingLatticeHypotheses).
The proof sketch with E_n (box events) is not formalised (it is argument, not a claim beyond the continuity).
Not formalised: the finite hyperedge comparison (intro:comparison) of cubic.tex (it is for hypergraphs; it concerns "P(o↔A, o↔T) ≥ P(o↔A) min P(a↔T)" which is the joint-gluing
inequality for hyperedges); the statement "the general bond criticality theorem does not imply the site assertion" (a remark).

Quasi-transitive paper.  Graph: I use a SIMPLE graph (`SimpleGraph V`), and the theorem for simple graphs.  The text of the theorem says
"infinite connected locally finite quasi-transitive undirected graph" and the proof says "The reduction ... permits us to work with
a simple graph", which suggests the printed theorem may include multigraphs (parallel edges, loops), with Aut a group of automorphisms
of the multigraph.  I did not formalize that more general reading (it would require automorphisms of multigraphs acting on edges); this is an ambiguity
and the simple-graph statement is the (formally weaker) reading; for the joint gluing theorem, which explicitly allows parallel edges,
I use the multigraph structure.
Quasi-transitive: the family of automorphism orbits `{y | ∃ φ : G ≃g G, φ x = y}` over x ∈ V is a finite set of sets.
Locally finite: neighbour sets finite.  Connected: `G.Connected`; infinite: `Infinite V`.  V : Type (universe 0).
The hypothesis p_c(G) < 1 is `pcBondAny G < 1` in I (note p_c ≤ 1 always since nonempty set; p_c = 1 possible).
Theorem thm:main is split in two theorems (readingQTMain, readingQTMainVertex), as the brief asks; the printed "Equivalently" is the
second.  Cor. cor:lattices: for every d ≥ 2, with the lattice graph (all of: infinite, connected, loc. finite, transitive) and no hypothesis p_c < 1
(the corollary proves it); readingLatticeHypotheses additionally records the verification claimed inside the proof (including p_c < 1).
"d ≥ 2" is `2 ≤ d`; Z^d is `Fin d → ℤ`; the case "in particular Z^3" is the instance d = 3.
The edge-probability ranges: `p_e ∈ [0,1]` modelled as `I`, per-edge.  Joint gluing: `o` a vertex, `A` nonempty set (hA), `T` arbitrary set
(possibly empty; then both sides are 0 and nothing breaks); `inf_{a ∈ A}` is `⨅ a ∈ A` in `ℝ≥0∞`, with A nonempty so it is not the junk ⊤ of an empty
index; the inequality is written `P(o↔A) * inf ≤ P(o↔A, o↔T)`, i.e. `≥` as printed, in ENNReal (no real-valued junk). "o ↔ A and o ↔ T": the
intersection of the two events (each with its own witnessing path).  For finite A the inf is attained (readingJointGluingMin).
Loops: allowed in `MultiGraph` (ends = s(v,v)); harmless.  Vertex deletion (mentioned in the section) is not part of the stated theorem.
The printed phrase "countably many vertices and edges" is `[Countable V] [Countable E]` (finite also allowed).
Not formalised: Theorems exponential/superpoly/structured, the volume growth discussion, Benjamini–Schramm conjecture (citation).
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of target O, family `percolation`: critical bond and site percolation on the
cubic lattice (`ℤ³`), critical bond percolation on quasi-transitive graphs, the joint gluing
inequality, and the lattice corollary. The claims are `sorry`-stated readings of the printed text.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ReaderC

/-! ### Cubic lattice (cubic.tex) -/

section Cubic

/-- Vertices of `ℤ^d`. -/
abbrev Zd (d : ℕ) : Type := Fin d → ℤ

/-- Nearest-neighbour relation on `ℤ^d`: the `ℓ¹` distance of the two points is one. -/
def NN {d : ℕ} (x y : Zd d) : Prop :=
  ∑ i, (x i - y i).natAbs = 1

/-- Nearest-neighbour edges of `ℤ^d`, as unordered pairs `s(x, y)` with `NN x y`. -/
def NNEdge (d : ℕ) : Type :=
  {e : Sym2 (Zd d) // ∃ x y, e = s(x, y) ∧ NN x y}

/-- Bond configuration law: independent edges, each open (`true`) with probability `p`.
The product is `Measure.infinitePi` of the Bernoulli laws `Ber(true, false, p)`. -/
noncomputable def bondMeas (d : ℕ) (p : unitInterval) : Measure (NNEdge d → Bool) :=
  Measure.infinitePi fun _ : NNEdge d => bernoulliMeasure true false p

/-- Site configuration law: independent vertices, each open with probability `p`. -/
noncomputable def siteMeas (d : ℕ) (p : unitInterval) : Measure (Zd d → Bool) :=
  Measure.infinitePi fun _ : Zd d => bernoulliMeasure true false p

/-- Bond connection `x ↔ y`: a finite path of open edges from `x` to `y`. Paths with zero edges
are allowed (`Relation.ReflTransGen` includes reflexivity). -/
def bondConn {d : ℕ} (ω : NNEdge d → Bool) (x y : Zd d) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e : NNEdge d, e.1 = s(a, b) ∧ ω e = true) x y

/-- Site connection `x ↔ y`: a finite nearest-neighbour path all of whose vertices are open,
endpoints included. A zero-edge path (`x = y`) requires `x` itself to be open. -/
def siteConn {d : ℕ} (ω : Zd d → Bool) (x y : Zd d) : Prop :=
  ω x = true ∧ Relation.ReflTransGen (fun a b => NN a b ∧ ω b = true) x y

/-- "There is an infinite open cluster" (bond). -/
def bondHasInf {d : ℕ} (ω : NNEdge d → Bool) : Prop :=
  ∃ x : Zd d, Set.Infinite {y | bondConn ω x y}

/-- "There is an infinite open cluster" (site). -/
def siteHasInf {d : ℕ} (ω : Zd d → Bool) : Prop :=
  ∃ x : Zd d, Set.Infinite {y | siteConn ω x y}

/-- The event "the origin belongs to an infinite open cluster" (bond), as printed for `θ`. -/
def bondOrigin {d : ℕ} : Set (NNEdge d → Bool) :=
  {ω | Set.Infinite {y : Zd d | bondConn ω 0 y}}

/-- The event "the origin belongs to an infinite open cluster" (site). -/
def siteOrigin {d : ℕ} : Set (Zd d → Bool) :=
  {ω | Set.Infinite {y : Zd d | siteConn ω 0 y}}

/-- Bond critical parameter as printed: `inf {p ∈ [0,1] : P_p(0 in an infinite open cluster) > 0}`.
The set is contained in `[0,1]` and contains `1` (every edge open), so the infimum is genuine. -/
noncomputable def pcBond (d : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ h : p ∈ Set.Icc (0 : ℝ) 1, 0 < bondMeas d ⟨p, h⟩ bondOrigin}

/-- Site critical parameter, the same formula with the site law. -/
noncomputable def pcSite (d : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ h : p ∈ Set.Icc (0 : ℝ) 1, 0 < siteMeas d ⟨p, h⟩ siteOrigin}

open Classical in
/-- `θ(p)` for bond percolation, with the real parameter restricted to `[0,1]`; outside `[0,1]` the
value is `0` by convention (never used: the critical parameter and the limit are in `[0,1]`). -/
noncomputable def thetaBond (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if h : p ∈ Set.Icc (0 : ℝ) 1 then bondMeas d ⟨p, h⟩ bondOrigin else 0

open Classical in
/-- `θ(p)` for site percolation; same convention as `thetaBond`. -/
noncomputable def thetaSite (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if h : p ∈ Set.Icc (0 : ℝ) 1 then siteMeas d ⟨p, h⟩ siteOrigin else 0

/-- Theorem thm:main, bond form: almost surely no infinite open cluster at the bond critical
parameter. Stated with the outer measure of the event (see the ambiguity notes below). -/
theorem reading_cubic_bond (h : pcBond 3 ∈ Set.Icc (0 : ℝ) 1) :
    bondMeas 3 ⟨pcBond 3, h⟩ {ω | bondHasInf ω} = 0 := by
  sorry

/-- Theorem thm:main, site form: almost surely no infinite open cluster at the site critical
parameter. -/
theorem reading_cubic_site (h : pcSite 3 ∈ Set.Icc (0 : ℝ) 1) :
    siteMeas 3 ⟨pcSite 3, h⟩ {ω | siteHasInf ω} = 0 := by
  sorry

/-- The continuity consequence (bond): `θ(p) → 0` as `p ↓ p_c`. -/
theorem reading_cubic_bond_continuity (h : pcBond 3 ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (thetaBond 3) (nhdsWithin (pcBond 3) (Set.Ioi (pcBond 3))) (𝓝 0) := by
  sorry

/-- The continuity consequence (site): `θ(p) → 0` as `p ↓ p_c`. -/
theorem reading_cubic_site_continuity (h : pcSite 3 ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (thetaSite 3) (nhdsWithin (pcSite 3) (Set.Ioi (pcSite 3))) (𝓝 0) := by
  sorry

end Cubic

/-! ### Multigraphs, quasi-transitivity and joint gluing (quasitransitive.tex) -/

section Graphs

/-- An undirected multigraph: a vertex type `V`, an edge type `E`, and the endpoint pair of each
edge (a `Sym2`, so loops and parallel edges are allowed). -/
structure MGraph (V E : Type) where
  ends : E → Sym2 V

variable {V E : Type}

/-- Bernoulli bond percolation on `G` with edge-open probabilities `p e ∈ [0,1]`: independent
edges, `Measure.infinitePi` of `Ber(true, false, p e)`. -/
noncomputable def MGraph.bondMeasP (G : MGraph V E) (p : E → unitInterval) :
    Measure (E → Bool) :=
  Measure.infinitePi fun e : E => bernoulliMeasure true false (p e)

/-- Bernoulli bond percolation with a single parameter `p`. -/
noncomputable def MGraph.bondMeas (G : MGraph V E) (p : unitInterval) : Measure (E → Bool) :=
  G.bondMeasP fun _ => p

/-- `x ↔ y`: a finite path of open edges (zero-edge paths allowed). -/
def MGraph.OpenConn (G : MGraph V E) (ω : E → Bool) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e : E, G.ends e = s(a, b) ∧ ω e = true) x y

/-- The open cluster `C_x` of `x`: the vertices joined to `x` by finite open paths. -/
def MGraph.cluster (G : MGraph V E) (ω : E → Bool) (x : V) : Set V :=
  {y | G.OpenConn ω x y}

/-- "There is an infinite open cluster". -/
def MGraph.HasInfCluster (G : MGraph V E) (ω : E → Bool) : Prop :=
  ∃ x : V, Set.Infinite (G.cluster ω x)

/-- Critical probability as printed:
`p_c(G) = inf {p ∈ [0,1] : P_p(there is an infinite open cluster) > 0}`. The set is contained in
`[0,1]`, so the infimum is in `[0,1]` (the value `0` would be the junk value of `sInf ∅`; the set is
nonempty for infinite connected graphs, since at `p = 1` every edge is open). -/
noncomputable def MGraph.pc (G : MGraph V E) : ℝ :=
  sInf {p : ℝ | ∃ h : p ∈ Set.Icc (0 : ℝ) 1, 0 < G.bondMeas ⟨p, h⟩ {ω | G.HasInfCluster ω}}

/-- Edge-endpoint-compatible vertex permutation: some bijection of the edges realises it. -/
def MGraph.IsAutV (G : MGraph V E) (σ : V ≃ V) : Prop :=
  ∃ τ : E ≃ E, ∀ e : E, G.ends (τ e) = Sym2.map (⇑σ) (G.ends e)

/-- Quasi-transitive: finitely many orbits of the automorphism group on vertices, stated as a
finite set of representatives meeting every orbit. -/
def MGraph.QuasiTransitive (G : MGraph V E) : Prop :=
  ∃ F : Finset V, ∀ v : V, ∃ r ∈ F, ∃ σ : V ≃ V, G.IsAutV σ ∧ σ r = v

/-- Locally finite: each vertex lies on finitely many edges. -/
def MGraph.LocallyFinite (G : MGraph V E) : Prop :=
  ∀ v : V, {e : E | v ∈ G.ends e}.Finite

/-- Connected: any two vertices are joined by a finite sequence of edges. -/
def MGraph.IsConnectedG (G : MGraph V E) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun a b => ∃ e : E, G.ends e = s(a, b)) x y

/-- Theorem thm:main, "no infinite cluster" form. For an infinite, connected, locally finite,
quasi-transitive graph with `p_c(G) < 1`, `P_{p_c}(there is an infinite open cluster) = 0`. -/
theorem reading_qt_no_infinite_cluster (G : MGraph V E) (hV : Infinite V)
    (hconn : G.IsConnectedG) (hloc : G.LocallyFinite) (hqt : G.QuasiTransitive)
    (hpc : G.pc < 1) :
    ∀ h : G.pc ∈ Set.Icc (0 : ℝ) 1, G.bondMeas ⟨G.pc, h⟩ {ω | G.HasInfCluster ω} = 0 := by
  sorry

/-- Theorem thm:main, "`|C_x| = ∞` has probability zero for every `x`" form. -/
theorem reading_qt_each_vertex (G : MGraph V E) (hV : Infinite V)
    (hconn : G.IsConnectedG) (hloc : G.LocallyFinite) (hqt : G.QuasiTransitive)
    (hpc : G.pc < 1) :
    ∀ h : G.pc ∈ Set.Icc (0 : ℝ) 1, ∀ x : V,
      G.bondMeas ⟨G.pc, h⟩ {ω | Set.Infinite (G.cluster ω x)} = 0 := by
  sorry

/-- Theorem thm:joint-gluing: for a countable multigraph with independent edge probabilities
`p e ∈ [0,1]`, a vertex `o`, a nonempty vertex set `A` and any vertex set `T`,
`P(o ↔ A, o ↔ T) ≥ P(o ↔ A) · inf_{a ∈ A} P(a ↔ T)`. The infimum is in `ℝ≥0∞`. -/
theorem reading_joint_gluing [Countable V] [Countable E] (G : MGraph V E)
    (p : E → unitInterval) (o : V) (A T : Set V) (hA : A.Nonempty) :
    G.bondMeasP p {ω | (∃ a ∈ A, G.OpenConn ω o a) ∧ (∃ t ∈ T, G.OpenConn ω o t)} ≥
      G.bondMeasP p {ω | ∃ a ∈ A, G.OpenConn ω o a} *
        ⨅ a ∈ A, G.bondMeasP p {ω | ∃ t ∈ T, G.OpenConn ω a t} := by
  sorry

end Graphs

/-! ### Lattices (quasitransitive.tex, Corollary cor:lattices) -/

section Lattices

/-- `ℤ^d` as a multigraph with nearest-neighbour edges (no parallel edges occur). -/
def latticeGraph (d : ℕ) : MGraph (Zd d) (NNEdge d) :=
  ⟨fun e => e.1⟩

/-- Corollary cor:lattices: for every `d ≥ 2`, nearest-neighbour bond percolation on `ℤ^d` has
almost surely no infinite cluster at its critical parameter. -/
theorem reading_lattices (d : ℕ) (hd : 2 ≤ d) :
    ∀ h : (latticeGraph d).pc ∈ Set.Icc (0 : ℝ) 1,
      (latticeGraph d).bondMeas ⟨(latticeGraph d).pc, h⟩
        {ω | (latticeGraph d).HasInfCluster ω} = 0 := by
  sorry

end Lattices

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, percolation file)

1. Product measure. `Measure.infinitePi` of the Bernoulli laws `bernoulliMeasure true false p`
   (mass `p` on `true` = open, `1 - p` on `false` = closed), indexed by edges (bond) or
   vertices (site). The parameter is `unitInterval`, so the Bernoulli laws are probability
   measures; for the real parameter used in `pc` and `θ` the membership in `[0,1]` is carried
   by a dependent `∃ h` (for `pc`) or by a `dite` with value `0` outside `[0,1]` (for `θ`).

2. Measurability. The events (cluster infinite, origin in an infinite cluster, existence of an
   infinite cluster) are countable unions and intersections of events determined by finitely many
   bits, hence measurable; I do not prove this. The statements use the outer measure `μ S`, which
   is the probability of `S` for measurable `S`, so the readings are not affected. `Measure.infinitePi`
   is itself defined only when the factors are probability measures, which holds here for
   parameters in `[0,1]`.

3. Connection on ℤ³ (cubic). Bond: `ReflTransGen` over the open edges; zero-edge paths give
   `x ↔ x` (also for closed `x`, since `ReflTransGen` is reflexive). Site: `ω x = true` and a
   `ReflTransGen` of nearest-neighbour steps into open vertices; so a zero-edge site path needs
   `x` open, as printed. Closed origin gives an empty origin cluster in the site model.

4. Infinite open cluster. For cubic.tex "there is an infinite open cluster" is
   `∃ x, C_x infinite` (the cluster of an open `x`). For closed `x` the cluster `{x}` is finite
   in the bond case, and empty in the site case, so the existential ranges over the open clusters
   as printed; the origin event is used for `p_c` and `θ`, as printed in cubic.tex.

5. `p_c`. `sInf` over the set of reals `p` for which the parameter lies in `[0,1]` and the
   probability is positive. The set lies in `[0,1]`; it is nonempty because `p = 1` gives
   probability one (every edge open, the origin cluster infinite on `ℤ³`), so the value is a
   genuine infimum. The theorem statements that use `pc` as the parameter are stated with
   `∀ h : pc ∈ Icc 0 1` (so the parameter is a `unitInterval` element); since `pc` is an infimum of
   a subset of `[0,1]` this is always true, so the `∀` is not vacuous.

6. Continuity consequence: `θ(p) → 0` as `p ↓ p_c`, read as `Tendsto` along
   `nhdsWithin p_c (Ioi p_c)` in `ℝ≥0∞`. `θ` is the outer measure of the origin event for
   `p ∈ [0,1]`, with value `0` outside (never reached as a value that matters near `p_c < 1`).
   The text's `P_p(E_n) ↓ θ(p)` argument is not restated; only the consequence.

7. Graphs (quasitransitive.tex). Multigraph model: `MGraph V E` with `ends : E → Sym2 V`, so
   parallel edges and loops are allowed. The text's Theorem thm:main is about "undirected graph";
   the reduction to simple graphs is in the text, and the statement is taken for the multigraph
   class, which contains the simple graphs. Loops do not change connectivity or clusters.

8. Automorphisms. `IsAutV G σ` means a bijection `σ` on vertices is induced by some bijection `τ`
   of edges with `ends (τ e) = Sym2.map σ (ends e)`. Quasi-transitivity: finitely many orbits of the
   automorphism group on vertices, stated as a finite set `F` of representatives meeting each
   orbit (`σ r = v` for some automorphism `σ` of the stated kind). Equivalent to the printed
   "finitely many orbits".

9. Locally finite: `{e | v ∈ ends e}` is finite for each `v`. Connected: any two vertices joined
   by a finite edge path (`ReflTransGen` of adjacency). Infinite: `Infinite V`.

10. Thm thm:main: two forms as separate theorems, with `pc < 1` as the hypothesis `hpc` and `pc`
    in `[0,1]` as the `∀ h`. The "`|C_x| = ∞`" form uses `Set.Infinite (G.cluster ω x)`.
    Hypotheses are all as printed; no extra hypotheses are added.

11. Joint gluing (thm:joint-gluing): countable `V` and `E`, parallel edges allowed (multigraph
    model), `p : E → unitInterval`. `P(o ↔ A)` is the event `∃ a ∈ A, o ↔ a`, `P(o↔A, o↔T)` is the
    conjunction of `∃ a ∈ A, o↔a` and `∃ t ∈ T, o↔t`. The infimum `inf_{a∈A}` is
    `⨅ a ∈ A` in `ℝ≥0∞` (A nonempty, so no empty infimum). The finite-A remark is not restated.

12. Lattice corollary: `Zd d = Fin d → ℤ`, `NNEdge d` the nearest-neighbour unordered pairs,
    `latticeGraph d` the corresponding multigraph. Statement: for `d ≥ 2`, almost surely no infinite
    cluster at `p_c(ℤ^d)` (bond). The cubic statement is the `d = 3` case of the separate cubic
    theorem, with its own site and bond forms.

13. Junk avoidance: no `Nat` subtraction (`natAbs` of integer differences), no `x/0`, `sInf` only
    over sets inside `[0,1]`, `ℝ≥0∞` for all probabilities, no `toReal` of `⊤`, no cardinalities
    (`Set.Infinite` is used instead of `ncard`), no `deriv`, no Bochner integrals.
-/

end WrapC
