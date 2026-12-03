import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace ReaderB

/-! Blind reading B of O137: the Monge ansatz for the three-marginal Coulomb cost.
See the comment block at the end of the file for every choice. -/

/-- Euclidean space of dimension `d`. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Coulomb cost on `(ℝ³)³`, valued in `ℝ≥0∞`, equal to `⊤` when two coordinates coincide.
In the other case all three norms are positive, so each inverse is a genuine real number. -/
noncomputable def coulombCost (x : Eu 3 × Eu 3 × Eu 3) : ℝ≥0∞ :=
  if x.1 = x.2.1 ∨ x.1 = x.2.2 ∨ x.2.1 = x.2.2 then ⊤
  else ENNReal.ofReal (‖x.1 - x.2.1‖⁻¹ + ‖x.1 - x.2.2‖⁻¹ + ‖x.2.1 - x.2.2‖⁻¹)

/-- Riesz cost `c_s = ∑_{i<j} |x_i - x_j|^{-s}` on `(ℝ^d)³`, `⊤` when two coordinates coincide.
(`Real.rpow` is only applied to positive bases, because coincidence is excluded first.) -/
noncomputable def rieszCost (d : ℕ) (s : ℝ) (x : Eu d × Eu d × Eu d) : ℝ≥0∞ :=
  if x.1 = x.2.1 ∨ x.1 = x.2.2 ∨ x.2.1 = x.2.2 then ⊤
  else ENNReal.ofReal (‖x.1 - x.2.1‖ ^ (-s) + ‖x.1 - x.2.2‖ ^ (-s) + ‖x.2.1 - x.2.2‖ ^ (-s))

/-- `Π(μ,μ,μ)`: probability measures on `(ℝ^d)³` all of whose three coordinate marginals are `μ`. -/
def Couplings {d : ℕ} (μ : Measure (Eu d)) : Set (Measure (Eu d × Eu d × Eu d)) :=
  {π | IsProbabilityMeasure π ∧ π.map (fun x => x.1) = μ ∧
    π.map (fun x => x.2.1) = μ ∧ π.map (fun x => x.2.2) = μ}

/-- `E(μ) = inf_π ∫ c dπ` in `ℝ≥0∞` (lower Lebesgue integral, so no junk integral; the
infimum in a complete lattice, so an empty or unbounded infimum is `⊤`, honestly). -/
noncomputable def Kantorovich {d : ℕ} (c : Eu d × Eu d × Eu d → ℝ≥0∞) (μ : Measure (Eu d)) :
    ℝ≥0∞ :=
  ⨅ π ∈ Couplings μ, ∫⁻ x, c x ∂π

/-- `(T₂, T₃)` is a Monge pair for `μ`: Borel measurable maps, with `(T_i)_# μ = μ`
(`Measure.map` of a measurable map is the pushforward `μ ∘ T⁻¹`). -/
def IsMongePair {d : ℕ} (μ : Measure (Eu d)) (T₂ T₃ : Eu d → Eu d) : Prop :=
  Measurable T₂ ∧ Measurable T₃ ∧ μ.map T₂ = μ ∧ μ.map T₃ = μ

/-- Cost of the Monge plan `(Id, T₂, T₃)_# μ`, namely `∫ c(x, T₂ x, T₃ x) dμ`, in `ℝ≥0∞`. -/
noncomputable def mongeCost {d : ℕ} (c : Eu d × Eu d × Eu d → ℝ≥0∞) (μ : Measure (Eu d))
    (T₂ T₃ : Eu d → Eu d) : ℝ≥0∞ :=
  ∫⁻ x, c (x, T₂ x, T₃ x) ∂μ

/-- The Monge infimum over all Monge pairs, in `ℝ≥0∞`. -/
noncomputable def mongeInf {d : ℕ} (c : Eu d × Eu d × Eu d → ℝ≥0∞) (μ : Measure (Eu d)) :
    ℝ≥0∞ :=
  ⨅ (T₂ : Eu d → Eu d) (T₃ : Eu d → Eu d) (_ : IsMongePair μ T₂ T₃), mongeCost c μ T₂ T₃

/-- `ρ` is a nonnegative `C_c^∞` density of total mass one with `√ρ ∈ C_c^∞`. -/
def IsGoodDensity {d : ℕ} (ρ : Eu d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫⁻ x, ENNReal.ofReal (ρ x) = 1 ∧
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
  ContDiff ℝ ∞ (fun x => Real.sqrt (ρ x)) ∧ HasCompactSupport (fun x => Real.sqrt (ρ x))

/-- The measure `μ = ρ dx`. -/
noncomputable def densityMeasure {d : ℕ} (ρ : Eu d → ℝ) : Measure (Eu d) :=
  (volume : Measure (Eu d)).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- The properties of Theorem thm:main / thm:riesz, for a general cost. -/
def NonattainmentProps {d : ℕ} (c : Eu d × Eu d × Eu d → ℝ≥0∞) (μ : Measure (Eu d)) : Prop :=
  Kantorovich c μ < ⊤ ∧
  (∃ π ∈ Couplings μ, ∫⁻ x, c x ∂π = Kantorovich c μ) ∧
  ∀ T₂ T₃ : Eu d → Eu d, IsMongePair μ T₂ T₃ → Kantorovich c μ < mongeCost c μ T₂ T₃

/-- Equality of infima, and finite-cost Monge pairs approaching the infimum. -/
def InfimaProps {d : ℕ} (c : Eu d × Eu d × Eu d → ℝ≥0∞) (μ : Measure (Eu d)) : Prop :=
  mongeInf c μ = Kantorovich c μ ∧
  ∀ ε : ℝ, 0 < ε → ∃ T₂ T₃ : Eu d → Eu d, IsMongePair μ T₂ T₃ ∧
    mongeCost c μ T₂ T₃ < ⊤ ∧ mongeCost c μ T₂ T₃ ≤ Kantorovich c μ + ENNReal.ofReal ε

/-- Theorem thm:main. -/
theorem readingMain :
    ∃ ρ : Eu 3 → ℝ, IsGoodDensity ρ ∧ NonattainmentProps coulombCost (densityMeasure ρ) := sorry

/-- Proposition prop:equal-infima, for the measure of Theorem thm:main: some `ρ` has the
properties of the theorem and moreover the infima agree and finite-cost pairs approach. -/
theorem readingEqualInfima :
    ∃ ρ : Eu 3 → ℝ, IsGoodDensity ρ ∧ NonattainmentProps coulombCost (densityMeasure ρ) ∧
      InfimaProps coulombCost (densityMeasure ρ) := sorry

/-- Abstract, first sentence: a good density for which the three-marginal Coulomb minimum
(attained by a coupling) is attained by no Monge pair. -/
theorem readingAbstract1 :
    ∃ ρ : Eu 3 → ℝ, IsGoodDensity ρ ∧
      (∃ π ∈ Couplings (densityMeasure ρ), ∫⁻ x, coulombCost x ∂π =
        Kantorovich coulombCost (densityMeasure ρ)) ∧
      ∀ T₂ T₃ : Eu 3 → Eu 3, IsMongePair (densityMeasure ρ) T₂ T₃ →
        mongeCost coulombCost (densityMeasure ρ) T₂ T₃ ≠
          Kantorovich coulombCost (densityMeasure ρ) := sorry

/-- Abstract, second sentence ("Nevertheless ..."), about the same measure. -/
theorem readingAbstract2 :
    ∃ ρ : Eu 3 → ℝ, IsGoodDensity ρ ∧
      (∀ T₂ T₃ : Eu 3 → Eu 3, IsMongePair (densityMeasure ρ) T₂ T₃ →
        mongeCost coulombCost (densityMeasure ρ) T₂ T₃ ≠
          Kantorovich coulombCost (densityMeasure ρ)) ∧
      InfimaProps coulombCost (densityMeasure ρ) := sorry

/-- Theorem thm:riesz. -/
theorem readingRiesz (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    ∃ ρ : Eu d → ℝ, IsGoodDensity ρ ∧ NonattainmentProps (rieszCost d s) (densityMeasure ρ) ∧
      InfimaProps (rieszCost d s) (densityMeasure ρ) := sorry

/-
AMBIGUITIES AND CHOICES (coulomb).
* Type: costs, integrals, E_* and the Monge infimum live in `ℝ≥0∞`. `+∞` is `⊤`, kept as `⊤`
  (no `toReal`, no `ENNReal.ofReal` of an infinite quantity). The coincident case is an explicit
  `if ... then ⊤`, so `‖x‖⁻¹` and `‖x‖ ^ (-s)` are evaluated only at positive norms
  (no `x/0 = 0`, no `rpow` of a nonpositive base). The Coulomb cost is a separate definition
  (inverse norms), not `rieszCost 3 1`.
* Integrals are `lintegral` (lower Lebesgue integral): defined for every function, no Bochner junk.
  The only Bochner-free normalisation is `∫⁻ ofReal ρ = 1`; for continuous compactly supported
  `ρ ≥ 0` this equals `∫ρ = 1`.
* E_* is `⨅ π ∈ Couplings μ, ∫⁻ c dπ` in `ℝ≥0∞`; empty infimum would be `⊤` (honest, not junk;
  the set is nonempty anyway via the product measure). "E_* finite" is `< ⊤`.
* Couplings: `IsProbabilityMeasure π` and three `Measure.map` of coordinate projections (measurable,
  so `Measure.map` is the true pushforward; for non measurable maps it would be `0`, avoided by
  the explicit `Measurable` conjuncts in `IsMongePair`).
* Borel maps: `Measurable` for the Borel sigma algebra of `EuclideanSpace ℝ (Fin d)` (a Borel space).
  The text's "a map defined on a set of full measure" is not used: maps are total.
* `ρ ∈ C_c^∞` is `ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ` (the `∞` of `open scoped ContDiff`
  is the finite-order-all-n smoothness, not analyticity). Same for `√ρ` with `Real.sqrt`,
  applied to `ρ x ≥ 0`. `μ = ρ dx` is `volume.withDensity (ofReal ∘ ρ)`.
* Strict inequality "every pair has cost strictly greater" is `E < cost` in `ℝ≥0∞`, so
  the infinite cost is allowed.
* "pairs with finite cost approach it": for every real `ε > 0` there is a Monge pair
  with `cost < ⊤` and `cost ≤ E + ofReal ε` (since `E < ⊤`, equivalent to infimum over finite-cost
  pairs equalling E). It is part of `InfimaProps`.
* Proposition prop:equal-infima refers to "the probability measure of Theorem thm:main": read as
  an existential: some `ρ` with all of thm:main's properties also has the infima properties
  (the statement for every `ρ` satisfying the theorem would be a different, stronger claim).
  The abstract's second sentence ("Nevertheless") is likewise about the same measure, so it is
  stated with nonattainment in the same existential. The abstract's first sentence says the
  "minimum" is not attained by any Monge pair; I include that it is a minimum (attained by a
  coupling) and use `≠` as printed there.
* thm:riesz: d is a natural number with `2 ≤ d`, cost `c_s`, the same structure as for Coulomb;
  `s` real with `0 < s`.
-/

end ReaderB
