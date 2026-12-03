import Mathlib

open MeasureTheory Filter Topology Manifold
open scoped ENNReal Classical

namespace ReaderC

-- Standard nonatomic probability space: standard Borel, a probability measure, no atoms.
def IsStdNonatomic (X : Type) [MeasurableSpace X] (μ : Measure X) : Prop :=
  StandardBorelSpace X ∧ IsProbabilityMeasure μ ∧ NoAtoms μ

-- A finite measurable partition: a finite family of measurable, pairwise disjoint sets covering X.
def IsFinPartition {X : Type} [MeasurableSpace X] (P : Finset (Set X)) : Prop :=
  (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set X)).PairwiseDisjoint id ∧ ⋃₀ (P : Set (Set X)) = Set.univ

-- Entropy of the join of T^{-j} P, j = 0, ..., n-1, in extended reals (bits).
-- Atoms of the join are indexed by tuples a : Fin n -> P. Empty atoms contribute 0 via log 0 = 0.
noncomputable def jointEntropy {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X)
    (P : Finset (Set X)) (n : ℕ) : ℝ≥0∞ :=
  ∑ a : Fin n → P,
    ENNReal.ofReal
      (-(μ.real (⋂ j : Fin n, (T^[j]) ⁻¹' (a j).val)) *
        Real.logb 2 (μ.real (⋂ j : Fin n, (T^[j]) ⁻¹' (a j).val)))

-- Kolmogorov-Sinai entropy in [0, infinity]:
-- sup over finite measurable partitions of the limsup of (1/n) H(join), in ENNReal.
-- Limit: the sequence (1/n) H_n is bounded by log_2 of the number of atoms, so limsup = limit
-- whenever the limit exists. The sup is over an arbitrary set, but ENNReal has no junk value.
noncomputable def KSEntropy {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (P : Finset (Set X)) (_ : IsFinPartition P),
    limsup (fun n : ℕ => ((n : ℝ≥0∞))⁻¹ * jointEntropy μ T P n) atTop

-- Smooth strictly positive densities on the charts of M, relative to Lebesgue measure on the
-- model space E = R^n (chart targets are transported by I to E).
def SmoothPosDensity {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (ν : Measure M) : Prop :=
  ∀ e ∈ atlas H M, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (I '' e.target) ∧
    (∀ x ∈ I '' e.target, 0 < f x) ∧
    ∀ A : Set H, A ⊆ e.target → MeasurableSet (I '' A) →
      ν (e.symm '' A) = ENNReal.ofReal (∫ x in I '' A, f x)

-- Existence of a smooth positive-volume model of (X, mu, T), with model H of dimension n
-- (I : model with corners for H). Compact manifold M, smooth positive probability density nu,
-- a C^infinity diffeomorphism S preserving nu, and a measurable isomorphism F : X0 -> M0 of
-- invariant conull sets with F ∘ T = S ∘ F on X0, where F and its inverse G are measurable.
def HasSmoothPosVolModel {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H M)
    (_ : IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : CompactSpace M)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (ν : Measure M) (_ : IsProbabilityMeasure ν)
    (S : M ≃ₘ^((⊤ : ℕ∞) : WithTop ℕ∞)⟮I, I⟯ M),
    SmoothPosDensity I ν ∧ MeasurePreserving (⇑S) ν ν ∧
    ∃ (X0 : Set X) (M0 : Set M),
      MeasurableSet X0 ∧ μ X0ᶜ = 0 ∧ (⇑T) ⁻¹' X0 = X0 ∧
      MeasurableSet M0 ∧ ν M0ᶜ = 0 ∧ (⇑S) ⁻¹' M0 = M0 ∧
      ∃ (F : X → M) (G : M → X), Measurable F ∧ Measurable G ∧
        (∀ x ∈ X0, F x ∈ M0) ∧ (∀ y ∈ M0, G y ∈ X0) ∧
        (∀ x ∈ X0, G (F x) = x) ∧ (∀ y ∈ M0, F (G y) = y) ∧
        (μ.restrict X0).map F = ν.restrict M0 ∧
        ∀ x ∈ X0, F ((⇑T) x) = (⇑S) (F x)

-- Theorem 1.1: existence of an ergodic invertible transformation of a standard nonatomic
-- probability space with zero KS entropy and no smooth positive-volume model in any finite
-- dimension, with or without boundary (closed model space, and half-space model with boundary).
theorem reading_thm_1_1 :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      IsStdNonatomic X μ ∧ MeasurePreserving (⇑T) μ μ ∧ Ergodic (⇑T) μ ∧
      KSEntropy μ (⇑T) = 0 ∧
      (∀ n : ℕ, ¬ HasSmoothPosVolModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) X μ T) ∧
      (∀ n : ℕ, ¬ HasSmoothPosVolModel (modelWithCornersEuclideanHalfSpace (n + 1)) X μ T) := sorry

end ReaderC

/- Ambiguities and choices (smoothmodel, reader C).

1. Standard nonatomic: Mathlib's StandardBorelSpace together with IsProbabilityMeasure and NoAtoms.
   The text says isomorphic modulo null sets to [0,1] with Lebesgue measure. A standard Borel space
   with a nonatomic probability measure is measure-isomorphic to that model (a standard fact, not
   formalized here). Lost: the explicit isomorphism is not part of the definition.

2. Entropy: h_mu(T) = sup over finite measurable partitions of the limit of (1/n) H(join of T^{-j}P),
   with values in ENNReal. Entropy of the join uses base-two logarithm, logb 2, and atoms of the join
   indexed by tuples a : Fin n -> P. Zero atoms contribute 0 since Real.log 0 = 0 in Mathlib
   (not a junk value of the entropy, since p log p -> 0). The limit is written as limsup in ENNReal,
   which is the limit whenever it exists (the sequence is bounded by log of atom count). Limsup in
   the complete lattice ENNReal has no junk value. The sup over partitions is in ENNReal, so an
   unbounded set of values gives infinity instead of a junk sSup of an unbounded real set.

3. Partitions: finite families of measurable, pairwise disjoint sets with union univ, as Finset
   (Set X). The empty set may occur as a part; it contributes 0 entropy, so this is harmless.

4. Smooth manifolds: the model is a finite-dimensional ChartedSpace H M with IsManifold I of class
   infinity, compact, where I is a model with corners for either the Euclidean space (closed case)
   or the half-space of dimension n+1 (manifolds with boundary). Non-orientable manifolds are allowed
   since no orientation structure is imposed. Lost: a closed manifold charted by half-spaces
   (mixed charts) is not separately treated; "with boundary" is the half-space model.

5. Smooth positive density: the density condition is given chartwise. For every chart e in the
   atlas, there is a smooth f on I(e.target) with f > 0 such that nu of e.symm(A) equals the
   Lebesgue integral of f over I(A) (Lebesgue measure on the model space R^n). The formula is for
   measurable I(A). The density is with respect to the model Lebesgue measure after transport by the
   model with corners, so the boundary is handled by smoothness up to the boundary (ContDiffOn on
   the image set in R^n). Not orientation-dependent. No assumption on the Jacobians of chart changes
   beyond the density relation (which forces it).

6. Smooth diffeomorphism S: Mathlib Diffeomorph with n equal to the smooth class infinity, written as
   M ≃ₘ^⊤⟮I, I⟯ M with (⊤ : ℕ∞) coerced into WithTop ℕ∞ (the top of WithTop ℕ∞ is analytic). S
   preserves nu by MeasurePreserving.

7. Invariant conull sets: X0 and M0 are measurable with null complement, and T^{-1} X0 = X0,
   S^{-1} M0 = M0. The brief allows invariance as T X0 = X0; for invertible maps both are equivalent.

8. The isomorphism F: functions F : X -> M and G : M -> X, both globally measurable. Global
   measurability is a harmless choice: any measurable map on X0 extends to X measurably by a
   constant off the measurable set X0. The conditions F(X0) subset M0, G(M0) subset X0, the inverse
   identities on X0 and M0, and the push-forward (mu restricted to X0) mapped by F equals (nu
   restricted to M0) make F and G measure isomorphisms between the conull sets. Conjugacy
   F(T x) = S(F x) is required on X0 only, as the brief asks (no continuity).

9. Ergodicity: Mathlib's Ergodic (T as function) mu. Invertibility: T is a MeasurableEquiv, so it is
   a bijection with measurable inverse. Measure preservation: MeasurePreserving T mu mu.

10. The theorem: Theorem 1.1 is an existential over the system X (a Type with MeasurableSpace), its
    measure, and its transformation. The no-model claims are universal over the dimension n and
    over the two model types, "with or without boundary". The abstract's sentence about one example
    excluding every finite dimension, including nonorientable and bounded models, is the same
    content as Theorem 1.1 (the example is one X, and the no-model clauses quantify over all
    dimensions and both boundary types); no further reading is added.

11. Avoid junk: the entropy is in ENNReal; partitions are finite; no Bochner integral is applied
    to non-integrable functions (the density integral is over the image of a measurable set in R^n,
    with f continuous, hence locally bounded on the target; the density relation is an equality of
    measures, not of integrals of junk). The density condition uses ∫ over I(A) with A measurable
    and I(A) measurable as a hypothesis, so no silent a.e. equality is hidden.

12. Fixed dimension: the model H and its charts are of dimension n (the Euclidean dimension of
    the model space). For the closed case the model space is E = R^n itself; for the boundary case
    it is the half-space model of dimension n+1 with model space R^(n+1).
-/
