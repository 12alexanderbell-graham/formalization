import Mathlib

open MeasureTheory ENNReal NNReal Set

namespace ReaderB

/-!
Reader B, O139.  Everything is measured in extended nonnegative reals, so no
real-valued infimum, square root or integral appears.
-/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- K is a compact convex body. -/
def IsBody (K : Set (E d)) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The uniform probability measure on `K`: Lebesgue restricted, divided by `|K|`. -/
noncomputable def unif (K : Set (E d)) : Measure (E d) :=
  (volume K)⁻¹ • volume.restrict K

/-- Borel probability measures supported on `Y` (`Y` closed, so `μ Yᶜ = 0`
is the same as `supp μ ⊆ Y`). -/
def Prob (Y : Set (E d)) : Set (Measure (E d)) :=
  {μ | IsProbabilityMeasure μ ∧ μ Yᶜ = 0}

/-- Couplings. -/
def Coupling (μ ν : Measure (E d)) : Set (Measure (E d × E d)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- Squared cost of a coupling, in `ℝ≥0∞`. -/
noncomputable def cplCost (π : Measure (E d × E d)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂π

/-- `W₂` as an `ℝ≥0∞`-valued infimum, with square root `x ^ (1/2 : ℝ)` (ENNReal.rpow,
exponent positive, so no junk).  The coupling set is nonempty (product measure). -/
noncomputable def W2 (μ ν : Measure (E d)) : ℝ≥0∞ :=
  (⨅ π ∈ Coupling μ ν, cplCost π) ^ (1 / 2 : ℝ)

/-- Squared transport cost of a map. -/
noncomputable def mapCost (ρ : Measure (E d)) (T : E d → E d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x - T x‖ ^ 2) ∂ρ

/-- `T` is a quadratic optimal transport map from `ρ` to `μ`. -/
def IsOptMap (ρ μ : Measure (E d)) (T : E d → E d) : Prop :=
  Measurable T ∧ ρ.map T = μ ∧
    ∀ S : E d → E d, Measurable S → ρ.map S = μ → mapCost ρ T ≤ mapCost ρ S

/-- `L²(ρ)` distance, as `ℝ≥0∞`. -/
noncomputable def L2dist (ρ : Measure (E d)) (S T : E d → E d) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖S x - T x‖ ^ 2) ∂ρ) ^ (1 / 2 : ℝ)

/-- Existence and uniqueness up to a `ρ`-null set (stated in the text). -/
theorem readingExistsUnique (hd : 2 ≤ d) (K Y : Set (E d)) (hK : IsBody K)
    (hY : IsCompact Y) (hYne : Y.Nonempty) :
    ∀ μ ∈ Prob Y, (∃ T, IsOptMap (unif K) μ T) ∧
      ∀ T T', IsOptMap (unif K) μ T → IsOptMap (unif K) μ T' → T =ᵐ[unif K] T' := sorry

/-- main:stability, estimate. -/
theorem readingStability (hd : 2 ≤ d) (K Y : Set (E d)) (hK : IsBody K)
    (hY : IsCompact Y) (hYne : Y.Nonempty) :
    ∃ C : ℝ≥0, ∀ μ ∈ Prob Y, ∀ ν ∈ Prob Y, ∀ Tμ Tν,
      IsOptMap (unif K) μ Tμ → IsOptMap (unif K) ν Tν →
        L2dist (unif K) Tμ Tν ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 3 : ℝ) := sorry

/-- The cube `[-1,1]^d`. -/
def cube (d : ℕ) : Set (E d) := {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- Exactly three atoms: three distinct points, positive masses. -/
def ThreeAtoms (μ : Measure (E d)) : Prop :=
  ∃ (y : Fin 3 → E d) (m : Fin 3 → ℝ≥0∞), Function.Injective y ∧ (∀ i, 0 < m i) ∧
    μ = ∑ i, m i • Measure.dirac (y i)

/-- Sharpness: no larger exponent works with any constant (for `K = Y = [-1,1]^d`). -/
theorem readingSharp (hd : 2 ≤ d) :
    ∀ p : ℝ, 1 / 3 < p → ∀ C : ℝ≥0, ∃ μ ∈ Prob (cube d), ∃ ν ∈ Prob (cube d),
      ThreeAtoms μ ∧ ThreeAtoms ν ∧ ∃ Tμ Tν,
        IsOptMap (unif (cube d)) μ Tμ ∧ IsOptMap (unif (cube d)) ν Tν ∧
        (C : ℝ≥0∞) * W2 μ ν ^ p < L2dist (unif (cube d)) Tμ Tν := sorry

/-- Letrouit's square-root estimate fails already for three-atom targets on the cube. -/
theorem readingSquareRootFails (hd : 2 ≤ d) :
    ∀ C : ℝ≥0, ∃ μ ∈ Prob (cube d), ∃ ν ∈ Prob (cube d),
      ThreeAtoms μ ∧ ThreeAtoms ν ∧ ∃ Tμ Tν,
        IsOptMap (unif (cube d)) μ Tμ ∧ IsOptMap (unif (cube d)) ν Tν ∧
        (C : ℝ≥0∞) * W2 μ ν ^ (1 / 2 : ℝ) < L2dist (unif (cube d)) Tμ Tν := sorry

/-- Abstract: one-third Hölder continuity of `μ ↦ T_μ`, constant uniform on `Prob Y`
(the quantifier order `∃ C ∀ μ ν` is the uniformity), together with optimality of the
exponent on the cube. -/
theorem readingAbstract (hd : 2 ≤ d) :
    (∀ K Y : Set (E d), IsBody K → IsCompact Y → Y.Nonempty →
      ∃ C : ℝ≥0, ∀ μ ∈ Prob Y, ∀ ν ∈ Prob Y, ∀ Tμ Tν,
        IsOptMap (unif K) μ Tμ → IsOptMap (unif K) ν Tν →
          L2dist (unif K) Tμ Tν ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 3 : ℝ)) ∧
    (∀ p : ℝ, 1 / 3 < p → ∀ C : ℝ≥0, ∃ μ ∈ Prob (cube d), ∃ ν ∈ Prob (cube d),
      ThreeAtoms μ ∧ ThreeAtoms ν ∧ ∃ Tμ Tν,
        IsOptMap (unif (cube d)) μ Tμ ∧ IsOptMap (unif (cube d)) ν Tν ∧
        (C : ℝ≥0∞) * W2 μ ν ^ p < L2dist (unif (cube d)) Tμ Tν) := sorry

/-
AMBIGUITIES AND CHOICES.
* Space: EuclideanSpace over the reals of dimension d, d at least 2 as hypothesis.
* rho: volume restricted to K, scaled by the inverse volume; K has positive finite
  volume (compact, nonempty interior), so the inverse is not junk.
* Prob(Y): probability measures with mu (Y complement) = 0; Y is compact hence closed,
  so this equals support contained in Y.  Measures are on the Borel sigma algebra.
* Couplings are probability measures on the product with the given marginals
  (map of fst, snd); the coupling set is nonempty (product measure), so the iInf is
  not the junk top.  W2 is an ENNReal; the square root is ENNReal.rpow with exponent
  one half (positive exponent, no junk), so no toReal.  W2 is finite for Prob(Y).
* Optimal map: a predicate IsOptMap (measurable, pushforward equals mu, cost
  minimal among measurable maps pushing forward to mu).  No choice function: the
  stability theorem quantifies over all optimal maps; existence and uniqueness a.e. are
  a separate theorem (as the text asserts them).  Since the stability statement
  is for all optimal maps, it is not vacuous only given readingExistsUnique.
* L2 distance: lintegral in ENNReal, then rpow one half; no Bochner integral.
* Constant: C is a nonnegative real (NNReal), cast to ENNReal; hence finite.
* Sharpness reading: for every p > 1/3 and every constant C there are three-atom
  targets mu, nu on the cube (and optimal maps) with C * W2^p strictly less than the
  L2 distance.  Fixed d >= 2 arbitrary (universal over d).  Exactly three atoms means
  three distinct points with positive masses, summing to a probability measure.
* The "1/3-Holder" and "uniform over targets in a fixed compact set" sentences are
  the same statement as readingStability (the constant precedes the targets).  The
  Letrouit statement is the p = 1/2 instance, stated separately.
* Junk avoided: no real infimum, no toReal, no Bochner integral, no division by zero
  (inverse of the volume is of a positive finite number; in ENNReal anyway).
-/

end ReaderB
