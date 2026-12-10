import Mathlib

/-!
# Blind reading C: smooth four-dimensional Poincare conjecture (family 381, target O)

Written only from `BRIEF.md` and `sources/excerpts.tex` in this folder.

Notation: `𝓡 4` is `modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))` (the model with no boundary),
`ℕ∞ω` is `WithTop ℕ∞`, `Cinf := ((⊤ : ℕ∞) : ℕ∞ω)` is C^∞ (not analytic `ω := ⊤ : ℕ∞ω`).

## Construction of the sphere and of the smooth structures

* S⁴ is `S4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`, the unit sphere in R^5 with the
  subspace topology. Its "standard" smooth structure is the one Mathlib provides by the instance
  `EuclideanSpace.instChartedSpaceSphere` (stereographic charts, model `EuclideanSpace ℝ (Fin 4)`).
  Mathlib proves this atlas is analytic (`EuclideanSpace.instIsManifoldSphere`), hence C^∞. The
  standard structure is therefore the one Lean picks by typeclass search on `S4`.

* A "smooth four-manifold" is a type `M : Type` with a topology, a `ChartedSpace (EuclideanSpace ℝ
  (Fin 4)) M` (atlas of charts to R^4) and `IsManifold (𝓡 4) Cinf M` (the transition maps are C^∞).
  Added for "closed": `T2Space M` (Hausdorff), `SecondCountableTopology M`, `CompactSpace M`. Boundary:
  `𝓡 4` is the model with no corners, so there is no boundary. Paracompactness is implied by
  compact + Hausdorff. Connectedness is not added; it follows from homotopy equivalence to S⁴.

* "Homotopy equivalent" is Mathlib's `HomotopyEquiv M S4` (`M ≃ₕ S4`), a homotopy equivalence (maps
  both ways with homotopies), not a homeomorphism.

* "Homeomorphic" is Mathlib's `Homeomorph` (`≃ₜ`) on the underlying topological spaces.

* "Diffeomorphic" is Mathlib's `Diffeomorph (𝓡 4) (𝓡 4) M S4 Cinf` (`≃ₘ^∞⟮𝓡 4, 𝓡 4⟯`): a C^∞
  bijection with C^∞ inverse, with respect to the charted structures. No orientation condition.

* "Another smooth structure on the same topological manifold": Lean has no type-level notion of
  "same underlying space with a different atlas" that is unambiguous, so I use a type synonym
  `S4' := S4` whose topology is by definition that of S4 (`inferInstanceAs`). A new smooth structure
  on S4 is then an arbitrary `ChartedSpace` on `S4'`, and the claim is that some such structure is
  smooth (`IsManifold`), homeomorphic to S4 by the identity-as-topology, and not diffeomorphic to the
  standard `S4` (both sides with their own structures).

Conservatism checks (where a choice could make the claim easier than the source means):

* C^∞ rather than analytic: C^ω-diffeomorphisms are C^∞-diffeomorphisms, so "not C^∞-diffeomorphic"
  is the stronger statement. Using C^∞ (not ω) for the conjecture and the claims is the conservative
  choice, and matches the usual meaning of "smooth".
* Diffeomorphic without orientation condition: "not diffeomorphic" is then the strongest possible
  non-equivalence. Orientation-preserving diffeomorphisms would make "not diffeomorphic" weaker.
* Closed (`CompactSpace`) and Hausdorff, second countable: added to the claimed exotic manifold, so
  its existence is a stronger statement. These are standard for "closed smooth manifold".
* Conjecture hypotheses are the same closed-manifold conditions, so its negation asks for a closed,
  Hausdorff, second countable manifold, which is the strongest reading of "closed smooth manifold".
* Dimension is fixed to 4 via `EuclideanSpace ℝ (Fin 4)`. A sphere that is not S⁴ is excluded by
  fixing the sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` in every claim.
* Universe: all manifolds live in `Type` (Type 0). Source is silent; this is the usual choice.

## Ambiguities and what the source leaves open

* The source's "smooth" is not defined in the excerpts. I took C^∞ (see above).
* "Standard S⁴" is not spelled out; I used Mathlib's stereographic atlas (analytic, so C^∞).
* Source says "homeomorphic to S⁴" in X:headline (2) and "By Freedman's theorem X is homeomorphic to
  S⁴" in the Yamabe paper. I used `Homeomorph`, which is what "homeomorphic" means.
* X:headline (2) is about `X_i # S` for any homotopy sphere S, not only X_i itself. I formalise only
  the sphere X_i itself (the brief asks for this). The existence of some such closed exotic manifold
  is what the headline needs.
* The sphere `X_i` is not constructed in Lean. Its properties are the content of the claims.
* "Another smooth structure on the same topological manifold" is formalised as in S4' above.
  Whether the source's `X` (Yamabe paper) is the same as `X_i` is not stated in the excerpts.
* Smoothness of the new structure on S4' is required only in the form `IsManifold (𝓡 4) Cinf`.
  The Yamabe paper's `X` could be smooth in a finer sense (e.g. analytic) - not an issue for the
  conservative reading, since analytic implies C^∞.
* The conjecture (`reading_spc4_false`) is about closed smooth manifolds homotopy equivalent to S⁴,
  not about homotopy spheres in general (which are a subclass with the same statement).

## Compilation

Run with `lake env lean -DautoImplicit=false` under the pin, lockfile as given in the brief.
-/

open scoped Manifold ContDiff Topology

namespace ReaderSPC

/-- C^∞ regularity in `ℕ∞ω` (the cast of `⊤ : ℕ∞`). -/
abbrev Cinf : ℕ∞ω := ((⊤ : ℕ∞) : ℕ∞ω)

/-- The standard four-sphere: the unit sphere in R^5 with the subspace topology. -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- A closed smooth four-manifold: a type with a topology, a C^∞ atlas modelled on R^4 with no
boundary, Hausdorff, second countable, and compact. Connectedness is implied by the homotopy
equivalence to S⁴ used in the conjecture, so it is not added. -/
def IsSmoothClosedFourManifold (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] : Prop :=
  IsManifold (𝓡 4) Cinf M ∧ T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M

/-- The smooth four-dimensional Poincare conjecture, as the source states it: every closed smooth
four-manifold homotopy equivalent to S⁴ is diffeomorphic to S⁴. -/
def SmoothPoincareConjecture4 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    IsSmoothClosedFourManifold M → ContinuousMap.HomotopyEquiv M S4 →
      Nonempty (Diffeomorph (𝓡 4) (𝓡 4) M S4 Cinf)

/-- Type synonym for S⁴ carrying a second chart structure. Its topology is by definition that of
S⁴, so "the same topological manifold" is literal. -/
def S4' : Type := S4

instance : TopologicalSpace S4' := inferInstanceAs (TopologicalSpace S4)

/-- The headline claim: the smooth four-dimensional Poincare conjecture is false. -/
theorem reading_spc4_false : ¬ SmoothPoincareConjecture4 := sorry

/-- There is a smooth closed four-manifold homeomorphic to S⁴ and not diffeomorphic to it. -/
theorem reading_exotic :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M),
      IsSmoothClosedFourManifold M ∧ Nonempty (Homeomorph M S4) ∧
        ¬ Nonempty (Diffeomorph (𝓡 4) (𝓡 4) M S4 Cinf) := sorry

/-- The topological four-sphere carries a smooth structure (a chart structure on S4') that is
smooth, homeomorphic to S⁴ (via the identity on the topological space), and not diffeomorphic to
the standard smooth S⁴. -/
theorem reading_other_structure :
    ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin 4)) S4',
      letI := A
      IsSmoothClosedFourManifold S4' ∧ Nonempty (Homeomorph S4' S4) ∧
        ¬ Nonempty (Diffeomorph (𝓡 4) (𝓡 4) S4' S4 Cinf) := sorry

end ReaderSPC
