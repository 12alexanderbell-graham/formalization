import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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
end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory
open scoped Manifold ContDiff

namespace ReaderB

/-! Reading of O128: zero entropy without a smooth positive-volume model. -/

/-- Standard nonatomic probability space: isomorphic modulo null sets to the unit interval with
Lebesgue measure, via a measure-preserving measurable bijection between conull measurable subsets. -/
def StdNonatomic {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ (A : Set X) (B : Set unitInterval) (f : X → unitInterval) (g : unitInterval → X),
    MeasurableSet A ∧ MeasurableSet B ∧ μ Aᶜ = 0 ∧ (volume : Measure unitInterval) Bᶜ = 0 ∧
    Measurable f ∧ Measurable g ∧ Set.MapsTo f A B ∧ Set.MapsTo g B A ∧
    Set.LeftInvOn g f A ∧ Set.RightInvOn g f B ∧
    μ.map f = (volume : Measure unitInterval) ∧ (volume : Measure unitInterval).map g = μ

/-- Entropy (base 2) of the join of the first `n` pullbacks of a finite partition `P : X → Fin k`
(labels of atoms; empty atoms allowed): Σ over words of −m log₂ m, `negMulLog` giving 0 at 0. -/
noncomputable def joinEnt {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) {k : ℕ}
    (P : X → Fin k) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin k, Real.negMulLog (μ {x | ∀ j : Fin n, P (T^[j] x) = w j}).toReal) / Real.log 2

/-- Entropy rate of a partition: the infimum of `H(join_n)/n` over `n ≥ 1`; by subadditivity (Fekete) this
equals the limit. -/
noncomputable def partEnt {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) {k : ℕ}
    (P : X → Fin k) : ℝ :=
  ⨅ n : ℕ, joinEnt T μ P (n + 1) / ((n : ℝ) + 1)

/-- Kolmogorov–Sinai entropy, in `[0,∞]`: supremum over finite measurable partitions. -/
noncomputable def ksEnt {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) : ENNReal :=
  ⨆ (k : ℕ) (P : X → Fin k) (_ : Measurable P), ENNReal.ofReal (partEnt T μ P)

/-- A smooth positive-volume model of `(X, μ, T)` on a compact `C^∞` manifold modelled on `I`
(of dimension `d`, `I = 𝓡 d` without boundary or `𝓡∂ d` with boundary; no orientation assumed). -/
def HasSmoothModel {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) {d : ℕ}
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ChartedSpace H M) (_ : IsManifold I ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
    (ν : Measure M) (S : M ≃ₘ^∞⟮I, I⟯ M) (F : X → M) (G : M → X) (A : Set X) (B : Set M),
    -- ν is a probability measure with strictly positive smooth local densities (up to the boundary)
    IsProbabilityMeasure ν ∧
    (∀ x : M, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ ∞ f (extChartAt I x).target ∧ (∀ y ∈ (extChartAt I x).target, 0 < f y) ∧
      ∀ s : Set M, MeasurableSet s → s ⊆ (extChartAt I x).source →
        ν s = ∫⁻ y in (extChartAt I x) '' s, ENNReal.ofReal (f y)) ∧
    -- S preserves ν
    MeasurePreserving S ν ν ∧
    -- F, G: measure-preserving mutually inverse measurable bijection between invariant conull sets
    MeasurableSet A ∧ MeasurableSet B ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 ∧
    (∀ x, x ∈ A ↔ T x ∈ A) ∧ (∀ y, y ∈ B ↔ S y ∈ B) ∧
    Measurable F ∧ Measurable G ∧ Set.MapsTo F A B ∧ Set.MapsTo G B A ∧
    Set.LeftInvOn G F A ∧ Set.RightInvOn G F B ∧
    μ.map F = ν ∧ ν.map G = μ ∧ (∀ x ∈ A, F (T x) = S (F x))

/-- Theorem 1.1: a single example, ergodic and invertible, of zero entropy, with no smooth
positive-volume model in any finite dimension, without boundary or with boundary. -/
theorem readingMain :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      StdNonatomic μ ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧ ksEnt T μ = 0 ∧
      (∀ d : ℕ, ¬ HasSmoothModel T μ (𝓡 d)) ∧
      (∀ (d : ℕ) [NeZero d], ¬ HasSmoothModel T μ (𝓡∂ d)) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES.
* Standard nonatomic: StdNonatomic is exactly "isomorphic mod null sets to ([0,1], Lebesgue)": a probability measure, with
  conull measurable A ⊆ X, B ⊆ [0,1] and mutually inverse measurable measure-preserving maps between them. I did not use
  StandardBorelSpace+NoAtoms (equivalent by the isomorphism theorem for Borel spaces, but that is a theorem).
* Invertible: T : X ≃ᵐ X is an everywhere measurable bijection (stronger than invertible mod 0; for the existence claim this is
  at least as strong as the paper's, noted). Ergodic is Mathlib's Ergodic T μ (measure preserving, and every invariant
  set is null or conull); X : Type (universe 0) loses nothing since X is isomorphic to [0,1] mod 0.
* Entropy: partitions are measurable P : X → Fin k (labelled atoms, possibly empty). H uses log base 2 as in the source
  (base immaterial for 0). join_n is the word-labelled partition (P(T^j x))_{j<n}. The limit of H/n exists by subadditivity and
  equals the infimum, so partEnt is the inf over n ≥ 1 (nonempty, bounded below by 0: no junk). ksEnt is the sup in ENNReal
  (⊤ allowed, so no unbounded-real-sup junk). "h = 0" is ksEnt T μ = 0. Real.negMulLog handles 0 log 0 = 0. Lost: the
  equality inf = lim is not stated as a theorem.
* Manifolds: Mathlib `IsManifold I ∞ M` with M : Type, T2, compact, and I = 𝓡 d (no boundary, model ℝ^d) or 𝓡∂ d (half-space,
  d ≥ 1 as NeZero is required; this includes boundaryless manifolds charted in the interior, and boundary points). No
  orientation is assumed. Dimension 0 appears only in the boundaryless statement. Second countability is not imposed (it is automatic
  for compact charted Hausdorff spaces). M lives in Type (universe 0): compact manifolds are second countable, so
  this loses nothing.
* Smooth positive volume: ν probability, and around every point x, in the extended chart at x (extChartAt), ν has density f with
  respect to Lebesgue measure on ℝ^d (Euclidean volume), f smooth (ContDiffOn within the chart target, hence up to the boundary)
  and strictly positive on the target. Measurable sets s in the chart source. This is chart-independent (Jacobians are
  smooth positive); only the chart at each point is used. Lost: no global statement that the density is independent of the atlas.
* Diffeomorphism S : M ≃ₘ^∞⟮I, I⟯ M, preserving ν (MeasurePreserving).
* Isomorphism F: F, G measurable functions on all of X, M, mutually inverse on measurable invariant conull sets A, B (invariance
  both ways since T, S are bijective: x ∈ A ↔ T x ∈ A), μ.map F = ν, ν.map G = μ, F∘T = S∘F on A. No continuity. Measurability of
  F on all of X is equivalent to on A by redefining off A.
* The abstract's sentence (not conjugate to any such diffeomorphism; boundary and nonorientable allowed; a single example
  excludes every finite dimension) is the order of quantifiers in readingMain (exists example, then for all d, both model types); no
  separate theorem is stated.
-/
end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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
end WrapC

