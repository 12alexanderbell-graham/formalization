import Mathlib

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
