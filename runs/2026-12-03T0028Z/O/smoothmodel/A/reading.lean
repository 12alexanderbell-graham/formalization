import Mathlib

/-!
# Reader A: zero entropy does not guarantee a smooth positive-volume model

Blind reading of Theorem `thm:main` (and the abstract) of the excerpt
`smoothmodel/sources/smoothmodel.tex`: there is an ergodic invertible measure-preserving
transformation of a standard nonatomic probability space, of zero Kolmogorov–Sinai entropy,
admitting no smooth positive-volume model on any compact finite-dimensional manifold, with or
without boundary, orientable or not.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold ENNReal

noncomputable section

namespace ReaderA

/-- `F : X → Y` is an isomorphism modulo null sets between `(X, μ)` and `(Y, ν)`: it restricts
to a bijection between measurable conull sets `X₀ ⊆ X` and `Y₀ ⊆ Y`, it is measurable with a
measurable inverse on those sets, and it carries `μ` to `ν`. -/
def IsoModNull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) (X₀ : Set X) (Y₀ : Set Y) (F : X → Y) : Prop :=
  MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
    Measurable F ∧ MapsTo F X₀ Y₀ ∧
    (∃ G : Y → X, Measurable G ∧ MapsTo G Y₀ X₀ ∧ InvOn G F X₀ Y₀) ∧
    MeasurePreserving F μ ν

/-- A standard nonatomic probability space: isomorphic, modulo null sets, to the unit
interval with Lebesgue probability. -/
def StandardNonatomic {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ (X₀ : Set X) (I₀ : Set ℝ) (F : X → ℝ),
      IsoModNull μ (volume.restrict (Icc (0 : ℝ) 1)) X₀ I₀ F

/-- A finite measurable partition, indexed by `Fin k` (empty pieces allowed). -/
def IsFinitePartition {X : Type*} [MeasurableSpace X] {k : ℕ} (P : Fin k → Set X) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = univ

/-- The atom of `⋁_{j=0}^{n-1} T^{-j} P` with itinerary `w`. -/
def joinAtom {X : Type*} (T : X → X) {k : ℕ} (P : Fin k → Set X) (n : ℕ)
    (w : Fin n → Fin k) : Set X :=
  ⋂ j : Fin n, (T^[(j : ℕ)]) ⁻¹' P (w j)

/-- `H_μ(⋁_{j=0}^{n-1} T^{-j} P)`: Shannon entropy (base 2, `0 log 0 = 0`) of the atom
probabilities of the join. -/
def joinEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) {k : ℕ}
    (P : Fin k → Set X) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin k, Real.negMulLog (μ (joinAtom T P n w)).toReal / Real.log 2

/-- Zero Kolmogorov–Sinai entropy: `h_μ(T) = sup_P lim_n (1/n) H_μ(⋁ T^{-j}P) = 0`. Since every
term is nonnegative, this says exactly that for every finite measurable partition the limit
exists and equals `0` (a `Tendsto` to `0`, along `n + 1` to avoid division by zero). -/
def ZeroKSEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∀ (k : ℕ) (P : Fin k → Set X), IsFinitePartition P →
    Tendsto (fun n : ℕ => joinEntropy μ T P (n + 1) / (n + 1 : ℝ)) atTop (𝓝 0)

/-- The Kolmogorov–Sinai entropy as a value in `[0, ∞]`, writing the limit (which exists by
subadditivity) as the infimum `inf_n (1/n) H_μ(⋁_{j<n} T^{-j}P)` (Fekete). -/
def ksEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (P : Fin k → Set X) (_ : IsFinitePartition P),
    ⨅ n : ℕ, ENNReal.ofReal (joinEntropy μ T P (n + 1) / (n + 1 : ℝ))

/-- Smooth positive probability volume: `ν` is a probability measure and, in a chart around
each point, `dν = f |dx_1 ⋯ dx_d|` with `f > 0` smooth on the chart image (up to the boundary
when the model is the half-space). -/
def SmoothPositiveVolume {d : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    (ν : Measure M) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ x : M, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ ∞ f (extChartAt I x).target ∧
      (∀ y ∈ (extChartAt I x).target, 0 < f y) ∧
      ∀ A : Set M, MeasurableSet A → A ⊆ (extChartAt I x).source →
        ν A = ∫⁻ y in (extChartAt I x) '' A, ENNReal.ofReal (f y)

/-- `(X, μ, T)` has a smooth positive-volume model with model space `I` (dimension `d`): a
compact Hausdorff `C^∞` manifold `M`, a smooth positive probability volume `ν`, a `C^∞`
diffeomorphism `S` preserving `ν`, and a measure-preserving isomorphism `F` between
invariant conull measurable sets with `F ∘ T = S ∘ F` there (no continuity of `F`). -/
def HasSmoothModel {d : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
    (_ : CompactSpace M) (_ : T2Space M) (_ : MeasurableSpace M) (_ : BorelSpace M)
    (ν : Measure M) (S : Diffeomorph I I M M ∞),
    SmoothPositiveVolume I ν ∧ MeasurePreserving S ν ν ∧
    ∃ (X₀ : Set X) (M₀ : Set M) (F : X → M),
      IsoModNull μ ν X₀ M₀ F ∧ T ⁻¹' X₀ = X₀ ∧ S ⁻¹' M₀ = M₀ ∧
      ∀ x ∈ X₀, F (T x) = S (F x)

/-- Theorem 1.1: there is an ergodic invertible measure-preserving transformation of a
standard nonatomic probability space, with zero entropy, having no smooth positive-volume
model in any finite dimension `d`, neither on a manifold without boundary (model `ℝ^d`) nor
on a manifold with smooth boundary (model the half-space of `ℝ^{d+1}`). -/
theorem reading_main :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      StandardNonatomic μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧ ZeroKSEntropy μ T ∧
      ∀ d : ℕ,
        ¬ HasSmoothModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) μ T ∧
        ¬ HasSmoothModel (modelWithCornersEuclideanHalfSpace (d + 1)) μ T := sorry

/-- The same statement with the entropy written as the value `h_μ(T) = 0` in `[0, ∞]`
(limit written as the infimum given by subadditivity). -/
theorem reading_main_value :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      StandardNonatomic μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧ ksEntropy μ T = 0 ∧
      ∀ d : ℕ,
        ¬ HasSmoothModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) μ T ∧
        ¬ HasSmoothModel (modelWithCornersEuclideanHalfSpace (d + 1)) μ T := sorry

end ReaderA

end

/-
Ambiguities and choices (Reader A).

1. "Standard nonatomic probability space" is written exactly as the text defines it:
   isomorphic modulo null sets to `[0,1]` with Lebesgue probability (`IsoModNull` with
   `volume.restrict (Icc 0 1)`). I did not use `StandardBorelSpace` plus `NoAtoms`, which is
   the same class up to completion but is not the text's definition.

2. Isomorphism mod null sets (`IsoModNull`): measurable conull sets `X₀, Y₀`, a measurable
   `F : X → Y` mapping `X₀` bijectively onto `Y₀` with a measurable inverse `G` on `Y₀`, and
   `F` pushing `μ` to `ν`. `F` and `G` are global measurable maps; their values off the null
   sets are irrelevant (any measurable map on `X₀` extends measurably), so nothing is lost.
   No continuity is required.

3. Invertible: `T : X ≃ᵐ X` (a measurable bijection with measurable inverse), measure-preserving
   and `Ergodic` in Mathlib's sense. Invertibility mod null sets would be an equivalent
   alternative.

4. Entropy. Finite measurable partitions are `Fin k`-indexed families of measurable,
   pairwise disjoint sets covering `X` (empty pieces allowed; they contribute `0`).
   `H` is base-2 Shannon entropy via `Real.negMulLog`, which already has `0 log 0 = 0`
   (no junk). The join `⋁_{j<n} T^{-j}P` is indexed by itineraries `w : Fin n → Fin k`;
   distinct itineraries give disjoint atoms, so the sum is the entropy of the atom
   probabilities. The limit is avoided as a junk value: `h_μ(T) = 0` is written as "for every
   finite partition, `(1/n) H(⋁) → 0`" (`Tendsto`), which is equivalent since the terms are
   nonnegative and the supremum of nonnegative limits vanishes iff each does. A second
   version (`ksEntropy`, in `[0, ∞]`) writes the limit as the infimum over `n ≥ 1`, which
   equals the limit by subadditivity (Fekete); the supremum is in `ℝ≥0∞`, where an unbounded
   family genuinely gives `⊤`. Indices are shifted to `n + 1` to avoid `x / 0`.

5. Manifolds. Mathlib's `ChartedSpace` + `IsManifold I ∞` over the model `I`:
   `modelWithCornersSelf ℝ ℝ^d` (no boundary) or `modelWithCornersEuclideanHalfSpace (d+1)`
   (smooth boundary allowed). Compactness and Hausdorffness are imposed; second
   countability follows from compactness. No orientation is involved anywhere in Mathlib's
   notion, so nonorientable manifolds are included. The manifold lives in `Type`; every
   compact manifold has cardinality at most the continuum, so it has a copy in `Type` and
   nothing is lost. The half-space model in Mathlib requires positive dimension; the
   zero-dimensional case is covered by the boundaryless model. (Every boundaryless manifold
   of positive dimension also admits a half-space atlas, so the two cases overlap; both are
   stated to follow the text.) Manifolds with corners other than these two models are not
   included. The measurable structure on `M` is the Borel one (`BorelSpace`).

6. Smooth positive volume: for each point, the extended chart `extChartAt I x` (with values in
   `ℝ^d`, landing in the half-space when there is boundary) carries `ν` on the chart domain
   to `f · Lebesgue` on the chart image, with `f` `C^∞` on the chart image (`ContDiffOn`, i.e.
   smooth up to the boundary in the half-space case) and strictly positive there. Written via
   `ν A = ∫⁻_{chart(A)} f` for measurable `A` inside the chart domain, avoiding `Measure.map`
   of a possibly non-measurable map. Positivity and smoothness in other compatible charts
   follow from the smoothness of transition maps.

7. Diffeomorphism: Mathlib's `Diffeomorph I I M M ∞` (a `C^∞` bijection with `C^∞` inverse);
   no orientation preservation is required. Preservation of `ν` is `MeasurePreserving`.

8. Conjugacy "on invariant conull sets": `T⁻¹ X₀ = X₀`, `S⁻¹ M₀ = M₀`, `F ∘ T = S ∘ F` on `X₀`,
   `F` an `IsoModNull` between `(X, μ, X₀)` and `(M, ν, M₀)`. "The manifold and its dimension may
   depend on the system": the existential over `M` sits inside the negation, after `∀ d`.

9. "A single example excludes every finite dimension": the `∃ X` precedes `∀ d`. The abstract
   adds nothing beyond Theorem 1.1 (it repeats it with "measurably conjugate" and lists
   nonorientable and boundary cases), so no separate abstract theorem is stated beyond the
   second (value-form) version of the same statement.
-/
