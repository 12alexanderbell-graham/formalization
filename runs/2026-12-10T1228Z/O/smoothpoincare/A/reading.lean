import Mathlib

/-!
# Blind reading A: "The smooth four-dimensional Poincaré conjecture is false" (family 381)

Reader A, run 2026-12-10T1228Z, target O. Written only from `BRIEF.md` and `sources/excerpts.tex`,
using Mathlib (OpenAI's pin) for general notions only.
-/

open scoped Manifold ContDiff ContinuousMap

namespace ReaderSPA

/-- The model space of a four-manifold: Euclidean `ℝ⁴` with its standard inner-product norm. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The round four-sphere `S⁴ = {x ∈ ℝ⁵ : ‖x‖ = 1}`, as a subtype of Euclidean `ℝ⁵`.
Its topology is the subspace topology from `ℝ⁵`. Its *standard* smooth structure is Mathlib's
stereographic atlas (`EuclideanSpace.instChartedSpaceSphere`), modelled on `ℝ⁴`, which Mathlib
proves to be an analytic manifold (`IsManifold (𝓡 4) ω`) and hence `C^∞`. -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- Sanity check: the standard `S⁴` is a `C^∞` manifold modelled on `ℝ⁴` without boundary. -/
example : IsManifold (𝓡 4) ∞ S4 := inferInstance
example : CompactSpace S4 := inferInstance
example : T2Space S4 := inferInstance

/-- "A closed smooth four-manifold" (unbundled): a type `M` with a topology, a charted-space
structure modelled on `ℝ⁴` (model with corners `𝓡 4 = 𝓘(ℝ, ℝ⁴)`, so empty boundary), whose
transition maps are `C^∞` (`IsManifold (𝓡 4) ∞`), Hausdorff, second countable and compact
("closed" = compact without boundary). -/
class IsClosedSmooth4Manifold (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] : Prop where
  isManifold : IsManifold (𝓡 4) ∞ M
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  compact : CompactSpace M

/-- The standard `S⁴` is a closed smooth four-manifold (sanity check of the class). -/
instance : IsClosedSmooth4Manifold S4 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- "`M` is homotopy equivalent to `S⁴`": there is a homotopy equivalence of topological spaces
(continuous maps both ways whose composites are homotopic to the identities). -/
def HomotopyEquivalentToS4 (M : Type) [TopologicalSpace M] : Prop :=
  Nonempty (M ≃ₕ S4)

/-- "`M` is homeomorphic to `S⁴`". -/
def HomeomorphicToS4 (M : Type) [TopologicalSpace M] : Prop :=
  Nonempty (M ≃ₜ S4)

/-- "`M` is diffeomorphic to (standard) `S⁴`": there is a `C^∞` diffeomorphism (a bijection,
`C^∞` with `C^∞` inverse, for the two smooth structures), no orientation condition. -/
def DiffeomorphicToS4 (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] : Prop :=
  Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4)

/-- The smooth four-dimensional Poincaré conjecture, as X-head.tex states it:
"every closed smooth manifold homotopy equivalent to `S⁴` is diffeomorphic to `S⁴`".
(A manifold homotopy equivalent to `S⁴` has dimension four for any reasonable notion, so the
quantification is over smooth four-manifolds; see the comment block.) -/
def SmoothPoincareConjecture4 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] [IsClosedSmooth4Manifold M],
    HomotopyEquivalentToS4 M → DiffeomorphicToS4 M

/-- Claim 1 (CONTENTS.md family 381, X-head.tex first paragraph, Yamabe abstract):
the smooth four-dimensional Poincaré conjecture is false. -/
theorem reading_spc4_false : ¬ SmoothPoincareConjecture4 := sorry

/-- Claim 2 (X:headline (2) for `X_i` itself; Yamabe introduction "By Freedman's theorem X is
homeomorphic to S⁴ … distinguishes the two smooth structures"): there is a closed smooth
four-manifold homeomorphic to `S⁴` and not diffeomorphic to it. -/
theorem reading_exotic :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E4 M),
      IsClosedSmooth4Manifold M ∧ HomeomorphicToS4 M ∧ ¬ DiffeomorphicToS4 M := sorry

/-- The topological four-sphere `S⁴` (same carrier, same subspace topology) equipped with a
possibly different atlas `c` modelled on `ℝ⁴`. Charts of a `ChartedSpace` are
open partial homeomorphisms for the *given* topology, so `c` is an atlas on the same
topological manifold. -/
def S4With (_c : ChartedSpace E4 S4) : Type := S4

instance (c : ChartedSpace E4 S4) : TopologicalSpace (S4With c) :=
  inferInstanceAs (TopologicalSpace S4)

instance (c : ChartedSpace E4 S4) : ChartedSpace E4 (S4With c) := c

/-- Claim 3 (Yamabe introduction: "another smooth structure on the same topological manifold"):
the topological four-sphere carries a smooth (`C^∞`) structure — an atlas on `S⁴`, compatible
with its subspace topology, with `C^∞` transition maps — such that the resulting smooth manifold
is not diffeomorphic to `S⁴` with its standard (stereographic) smooth structure. -/
theorem reading_other_structure :
    ∃ c : ChartedSpace E4 S4,
      IsManifold (𝓡 4) ∞ (S4With c) ∧ IsEmpty (S4With c ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4) := sorry

end ReaderSPA

/-!
## Choices, ambiguities, and why they do not make the claims easier

* **S⁴.** `Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`: the unit sphere of Euclidean `ℝ⁵`
  (`L²` norm, so it is the round sphere, not the sup-norm cube boundary — topologically the same
  anyway), subspace topology. "Standard `S⁴`" = Mathlib's stereographic atlas
  (`EuclideanSpace.instChartedSpaceSphere`, analytic, hence `C^∞` via `IsManifold.of_le`). This is
  the usual standard smooth structure; it is genuinely `S⁴` (compact, Hausdorff, dimension 4).
* **Smooth four-manifold.** Topological space + `ChartedSpace (EuclideanSpace ℝ (Fin 4))` +
  `IsManifold (𝓡 4) ∞` (all transition maps `C^∞`; the maximal atlas is the induced smooth
  structure). Model `𝓡 4 = modelWithCornersSelf`, so no boundary. Smoothness class `C^∞`, not
  analytic (`ω`) and not `C^k`: the source says "smooth". Requiring analytic would restrict the
  counterexamples (harder), `C^k` finite would change the notion; `C^∞` is the standard meaning.
  Hausdorff and second countable are imposed (standard definition); "closed" = compact without
  boundary, so `CompactSpace` is imposed. Connectedness is not imposed: it follows from being
  homotopy equivalent / homeomorphic to `S⁴`. Orientation is not imposed (X:headline (2) says "is
  not diffeomorphic", with no orientation; for target `S⁴` this makes no difference since `S⁴`
  has an orientation-reversing diffeomorphism).
  Why not easier: in claim 1 the conjecture quantifies over manifolds, so *more* hypotheses
  (Hausdorff, second countable, compact, no boundary, `C^∞`) make the conjecture weaker and its
  negation harder; dropping them (e.g. a non-Hausdorff or non-compact "manifold") would have made
  the negation easier, which is why they are all kept. In claims 2 and 3 the witness must satisfy
  all of them, again the hard direction.
* **Dimension.** The source's conjecture says "every closed smooth manifold homotopy equivalent
  to `S⁴`" with no dimension. I quantify over four-manifolds. A closed manifold of dimension `n`
  homotopy equivalent to `S⁴` has `n = 4` (top homology mod 2), so this restriction loses nothing;
  stating it over all model dimensions would be equivalent but heavier. It only restricts the
  hypotheses of the conjecture's ∀, i.e. it could at most make the conjecture weaker by a
  mathematically vacuous amount — not a gain.
* **Homotopy equivalent.** `Nonempty (M ≃ₕ S4)` (`ContinuousMap.HomotopyEquiv`): the standard
  notion, for the underlying topological spaces.
* **Homeomorphic.** `Nonempty (M ≃ₜ S4)` (`Homeomorph`), standard.
* **Diffeomorphic.** `Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4)`, i.e. `Diffeomorph (𝓡 4) (𝓡 4) M S4 ∞`:
  a bijection, `C^∞` with `C^∞` inverse. "Not diffeomorphic" = no such map exists (`¬ Nonempty`,
  `IsEmpty`). A weaker notion (e.g. `C^1`) would make "not diffeomorphic" harder; a stronger one
  (e.g. analytic, or orientation-preserving only) would make it easier — I use exactly `C^∞`,
  unoriented, the standard and the one the source means.
* **Universe.** All manifolds live in `Type` (universe 0). The conjecture is stated for `Type`
  only, so its negation asks for a counterexample in `Type`; any concrete manifold (a quotient /
  subspace of Euclidean data) lives there, and this is the natural reading. A universe-polymorphic
  conjecture would be negated by a counterexample in any one universe; fixing `Type` is no easier.
* **Claim 3, "the same topological manifold".** The carrier is the type `S4` itself with its
  subspace topology (the type synonym `S4With c` only changes which `ChartedSpace` instance is
  used, the topology is literally `S4`'s). "A smooth structure" = an atlas `c` modelled on `ℝ⁴`
  whose charts are open partial homeomorphisms for that topology, with `C^∞` transitions
  (`IsManifold (𝓡 4) ∞`). Not diffeomorphic = no `C^∞` diffeomorphism at all to the standard
  `S⁴` (not merely "the identity is not a diffeomorphism", which would be far easier: e.g.
  pulling back the standard atlas along a non-smooth self-homeomorphism gives a different
  but diffeomorphic structure). Compactness/Hausdorff/second countability are automatic for the
  carrier `S4`.
* **Left open by the source / not formalized:** the knot-bar construction `X(K₀,K₁)`, the skein
  lasagna module, Yamabe invariants, handle decompositions, connected sums `X_i # S`, orientation
  of `S`, Freedman's theorem — none is needed for the three existence/negation statements, and the
  claims are stated as pure existence (no specific `X_i` is named). The Yamabe abstract's
  "smooth homotopy four-sphere" (homotopy equivalent rather than homeomorphic) is weaker than claim 2's
  "homeomorphic"; I followed X:headline (2) and the Yamabe introduction ("homeomorphic to `S⁴`").
  Claims 1, 2, 3 are mathematically equivalent given Freedman (1 ⇐ 2 directly since homeomorphic
  implies homotopy equivalent; 2 ⇔ 3 by transporting the atlas along a homeomorphism).
-/
