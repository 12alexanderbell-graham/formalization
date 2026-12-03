import Mathlib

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
