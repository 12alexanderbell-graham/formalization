import Mathlib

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
