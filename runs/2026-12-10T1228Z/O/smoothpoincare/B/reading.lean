import Mathlib

open scoped Manifold ContDiff

namespace ReaderSPB

/-- The model space of a four-manifold without boundary. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard S⁴: the unit sphere of ℝ⁵ with the subspace topology. -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
  ⟨by simp⟩

/-- The standard smooth structure on S⁴ (Mathlib's stereographic atlas, analytic hence C^∞). -/
@[instance_reducible] noncomputable def stdCharts : ChartedSpace E4 S4 := EuclideanSpace.instChartedSpaceSphere

/-- Two charted spaces modelled on ℝ⁴ are diffeomorphic (C^∞, boundaryless model `𝓡 4`,
orientation ignored). The two charted structures are explicit arguments so that two different
structures on one underlying type can be compared. -/
def SmoothDiffeo (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    (cM : ChartedSpace E4 M) (cN : ChartedSpace E4 N) : Prop :=
  letI := cM
  letI := cN
  Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)

/-- A closed connected smooth (C^∞) four-manifold: Hausdorff, second countable, compact,
connected, with a maximal C^∞ atlas on ℝ⁴ (no boundary) compatible with the topology. -/
structure ClosedSmooth4 where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [sc : SecondCountableTopology carrier]
  [cpt : CompactSpace carrier]
  [conn : ConnectedSpace carrier]
  [charts : ChartedSpace E4 carrier]
  [smooth : IsManifold (𝓡 4) ∞ carrier]

attribute [instance] ClosedSmooth4.top ClosedSmooth4.t2 ClosedSmooth4.sc ClosedSmooth4.cpt
  ClosedSmooth4.conn ClosedSmooth4.charts ClosedSmooth4.smooth

/-- The smooth four-dimensional Poincaré conjecture: every closed smooth four-manifold
homotopy equivalent to S⁴ is diffeomorphic to (standard) S⁴. -/
def SmoothPoincare4 : Prop :=
  ∀ M : ClosedSmooth4, Nonempty (ContinuousMap.HomotopyEquiv M.carrier S4) →
    SmoothDiffeo M.carrier S4 M.charts stdCharts

theorem reading_spc4_false : ¬ SmoothPoincare4 := sorry

theorem reading_exotic :
    ∃ M : ClosedSmooth4, Nonempty (M.carrier ≃ₜ S4) ∧
      ¬ SmoothDiffeo M.carrier S4 M.charts stdCharts := sorry

theorem reading_other_structure :
    ∃ (c : ChartedSpace E4 S4), (letI := c; IsManifold (𝓡 4) ∞ S4) ∧
      ¬ SmoothDiffeo S4 S4 c stdCharts := by
  sorry

/-
Choices and ambiguities.

* S⁴ is `Metric.sphere 0 1 ⊂ EuclideanSpace ℝ (Fin 5)` with the subspace topology; standard smooth
  structure is Mathlib's stereographic atlas (`EuclideanSpace.instChartedSpaceSphere`), modelled on
  `EuclideanSpace ℝ (Fin 4)`. Mathlib proves it is analytic (so C^∞). Needs `Fact (finrank = 4+1)`,
  given by a local instance.
* Smooth manifold: Hausdorff, second countable, compact, connected, `ChartedSpace E4 M` and
  `IsManifold (𝓡 4) ∞ M` (C^∞; `∞` is `((⊤:ℕ∞):WithTop ℕ∞)`, not ω). No boundary (𝓡 4). In Mathlib
  `IsManifold` means the transition maps lie in the groupoid, i.e. the atlas is maximal-compatible
  (`maximalAtlas`), so "smooth structure" = a ChartedSpace structure with IsManifold; ChartedSpace
  charts are homeomorphisms for the ambient topology, so it is a smooth structure on that topology.
  Connectedness is redundant in the Poincaré hypothesis (follows from homotopy equivalence to S⁴),
  and in `reading_exotic` (follows from homeomorphism), so it does not strengthen the claims.
  Hausdorff/second-countability are standard and not weakening: dropping them would only
  make counterexamples easier (long line etc.); we include them, so claim 1/2 are the harder ones.
* Universe: Type 0. Every closed manifold is homeomorphic to one in Type 0, so no loss; for the
  negation, a Type 0 counterexample is a counterexample in any universe.
* Homotopy equivalent: `Nonempty (HomotopyEquiv M S4)` (Mathlib, continuous maps, not smooth).
  Homeomorphic: `≃ₜ`. Diffeomorphic: Mathlib `Diffeomorph` of class ∞ (bijection, C^∞ both ways),
  orientation not required; an orientation-preserving version is equivalent here since S⁴ has an
  orientation-reversing diffeomorphism (a reflection), and for any M a diffeo to S4 can be composed
  with it. Class ∞ (not C^1) is the standard meaning; by smoothing theory C^k diffeo for k≥1 is
  equivalent anyway.
* SmoothDiffeo takes the charted structures explicitly (via `letI`) so the new structure
  on the type S4 can be compared with the standard one without instance clash.
* Claim 3: the topological four-sphere is `S4` with its topology; a new smooth structure is a
  `ChartedSpace E4 S4` (relative to that same topology, so charts are homeomorphisms) plus
  `IsManifold (𝓡 4) ∞`. Source leaves open: that the structure be on the identical topology
  (stated) vs. a homeomorphic copy (that is claim 2). T2/compact/second countable are automatic
  from the topology of S4. The statement does not say infinitely many; only one.
* Source details not formalised: Khovanov/lasagna, handle decompositions, Yamabe invariant,
  and "oriented smooth homotopy sphere" connected sum (part (2) for all S); only the existence
  and conjecture-negation claims were asked. Freedman's theorem is not assumed.
-/

end ReaderSPB
