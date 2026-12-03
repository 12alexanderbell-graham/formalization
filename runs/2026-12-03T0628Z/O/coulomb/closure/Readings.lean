import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading A of O137: the Monge ansatz for the three-marginal Coulomb cost

All costs live in `ENNReal`, so the value `+∞` on coincident coordinates is a genuine value
(`⊤`), every integral of a cost is a lower Lebesgue integral `∫⁻`, and every infimum is an
`ENNReal` infimum (an empty infimum would be `⊤`; it never is empty, see the comments).
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ReaderA

/-- `ℝ^d` with its Euclidean norm (`|·|` in the text). -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One Coulomb pair term `1/|x - y|`, set to `+∞` (`⊤`) when the two points coincide.
When `x ≠ y` the denominator is positive, so no division by zero occurs. -/
noncomputable def coulombPair {d : ℕ} (x y : Rd d) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (1 / ‖x - y‖)

/-- The Coulomb cost (eq:cost) on `(ℝ³)³`. It is `+∞` as soon as two coordinates coincide. -/
noncomputable def coulombCost (x₁ x₂ x₃ : Rd 3) : ENNReal :=
  coulombPair x₁ x₂ + coulombPair x₁ x₃ + coulombPair x₂ x₃

/-- One Riesz pair term `|x - y|^{-s}`, set to `+∞` when the points coincide.
When `x ≠ y` the base of `Real.rpow` is positive. -/
noncomputable def rieszPair {d : ℕ} (s : ℝ) (x y : Rd d) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (‖x - y‖ ^ (-s))

/-- The Riesz cost (eq:riesz-cost) `c_s = ∑_{i<j} |x_i - x_j|^{-s}` on `(ℝ^d)³`. -/
noncomputable def rieszCost {d : ℕ} (s : ℝ) (x₁ x₂ x₃ : Rd d) : ENNReal :=
  rieszPair s x₁ x₂ + rieszPair s x₁ x₃ + rieszPair s x₂ x₃

/-- `π ∈ Π(μ, μ, μ)`: a probability measure on `(ℝ^d)³` (Borel, the product sigma-algebra)
whose three coordinate marginals all equal `μ`. -/
def IsCoupling {d : ℕ} (μ : Measure (Rd d)) (π : Measure (Rd d × Rd d × Rd d)) : Prop :=
  IsProbabilityMeasure π ∧ π.map (fun p => p.1) = μ ∧ π.map (fun p => p.2.1) = μ ∧
    π.map (fun p => p.2.2) = μ

/-- `∫ c dπ` for a cost on `(ℝ^d)³`, as a lower Lebesgue integral in `ENNReal`. -/
noncomputable def planCost {d : ℕ} (c : Rd d → Rd d → Rd d → ENNReal)
    (π : Measure (Rd d × Rd d × Rd d)) : ENNReal :=
  ∫⁻ p, c p.1 p.2.1 p.2.2 ∂π

/-- The Kantorovich value `inf_{π ∈ Π(μ,μ,μ)} ∫ c dπ` in `ENNReal`
(`E_*(μ)` for the Coulomb cost, `E_s(μ)` for the Riesz cost). -/
noncomputable def kantorovich {d : ℕ} (c : Rd d → Rd d → Rd d → ENNReal)
    (μ : Measure (Rd d)) : ENNReal :=
  ⨅ (π : Measure (Rd d × Rd d × Rd d)) (_ : IsCoupling μ π), planCost c π

/-- `E_*(μ)`. -/
noncomputable def Estar (μ : Measure (Rd 3)) : ENNReal := kantorovich coulombCost μ

/-- An admissible (measure-preserving) Borel pair: `T₂, T₃` Borel measurable with
`(T₂)_# μ = (T₃)_# μ = μ`, the pushforward being `Measure.map`, which for a measurable map is
literally `A ↦ μ (T⁻¹ A)` on Borel sets. -/
def IsPreservingPair {d : ℕ} (μ : Measure (Rd d)) (T₂ T₃ : Rd d → Rd d) : Prop :=
  Measurable T₂ ∧ Measurable T₃ ∧ μ.map T₂ = μ ∧ μ.map T₃ = μ

/-- The cost `∫ c(x, T₂ x, T₃ x) dμ(x)` of the Monge plan of a pair, in `ENNReal`
(possibly `⊤`). -/
noncomputable def mongeCost {d : ℕ} (c : Rd d → Rd d → Rd d → ENNReal) (μ : Measure (Rd d))
    (T₂ T₃ : Rd d → Rd d) : ENNReal :=
  ∫⁻ x, c x (T₂ x) (T₃ x) ∂μ

/-- The Monge infimum over admissible Borel pairs, in `ENNReal`. -/
noncomputable def mongeInf {d : ℕ} (c : Rd d → Rd d → Rd d → ENNReal)
    (μ : Measure (Rd d)) : ENNReal :=
  ⨅ (T₂ : Rd d → Rd d) (T₃ : Rd d → Rd d) (_ : IsPreservingPair μ T₂ T₃), mongeCost c μ T₂ T₃

/-- The regularity hypotheses on the density: `ρ ≥ 0`, `∫ ρ = 1` (with integrability stated
so the Bochner integral is not a junk value), `ρ ∈ C_c^∞`, `√ρ ∈ C_c^∞`
(`Real.sqrt` is applied only to the nonnegative values of `ρ`). -/
def IsSmoothDensity {d : ℕ} (ρ : Rd d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    ContDiff ℝ ∞ (fun x => Real.sqrt (ρ x)) ∧ HasCompactSupport (fun x => Real.sqrt (ρ x))

/-- `μ = ρ dx`. -/
noncomputable def densityMeasure {d : ℕ} (ρ : Rd d → ℝ) : Measure (Rd d) :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- "Pairs with finite cost approach it": a sequence of admissible pairs, each of finite cost,
whose costs converge (in `ENNReal`) to the value `E`. -/
def FiniteCostPairsApproach {d : ℕ} (c : Rd d → Rd d → Rd d → ENNReal) (μ : Measure (Rd d))
    (E : ENNReal) : Prop :=
  ∃ T₂ T₃ : ℕ → Rd d → Rd d,
    (∀ n, IsPreservingPair μ (T₂ n) (T₃ n)) ∧ (∀ n, mongeCost c μ (T₂ n) (T₃ n) < ⊤) ∧
    Tendsto (fun n => mongeCost c μ (T₂ n) (T₃ n)) atTop (𝓝 E)

/-- Theorem thm:main. -/
theorem reading_thm_main :
    ∃ ρ : Rd 3 → ℝ, IsSmoothDensity ρ ∧
      Estar (densityMeasure ρ) < ⊤ ∧
      (∃ π, IsCoupling (densityMeasure ρ) π ∧
        planCost coulombCost π = Estar (densityMeasure ρ)) ∧
      ∀ T₂ T₃ : Rd 3 → Rd 3, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
        Estar (densityMeasure ρ) < mongeCost coulombCost (densityMeasure ρ) T₂ T₃ := sorry

/-- Proposition prop:equal-infima, stated for "the probability measure `μ` of Theorem
thm:main": one density having all the properties of thm:main and those of the proposition. -/
theorem reading_prop_equal_infima :
    ∃ ρ : Rd 3 → ℝ, IsSmoothDensity ρ ∧
      Estar (densityMeasure ρ) < ⊤ ∧
      (∃ π, IsCoupling (densityMeasure ρ) π ∧
        planCost coulombCost π = Estar (densityMeasure ρ)) ∧
      (∀ T₂ T₃ : Rd 3 → Rd 3, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
        Estar (densityMeasure ρ) < mongeCost coulombCost (densityMeasure ρ) T₂ T₃) ∧
      mongeInf coulombCost (densityMeasure ρ) = Estar (densityMeasure ρ) ∧
      FiniteCostPairsApproach coulombCost (densityMeasure ρ) (Estar (densityMeasure ρ)) := sorry

/-- Abstract, first sentence: a smooth compactly supported probability density on `ℝ³` with a
smooth compactly supported square root, for which the Coulomb transport minimum (a minimum:
attained by some coupling) is not attained by any measure-preserving Borel pair. -/
theorem reading_abstract_sentence1 :
    ∃ ρ : Rd 3 → ℝ, IsSmoothDensity ρ ∧
      (∃ π, IsCoupling (densityMeasure ρ) π ∧
        planCost coulombCost π = Estar (densityMeasure ρ)) ∧
      ∀ T₂ T₃ : Rd 3 → Rd 3, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
        mongeCost coulombCost (densityMeasure ρ) T₂ T₃ ≠ Estar (densityMeasure ρ) := sorry

/-- Abstract, first and second sentences together (the second speaks of the same density):
additionally the Monge and Kantorovich infima agree and some preserving pairs have costs
converging to the Kantorovich minimum. -/
theorem reading_abstract_sentences12 :
    ∃ ρ : Rd 3 → ℝ, IsSmoothDensity ρ ∧
      (∃ π, IsCoupling (densityMeasure ρ) π ∧
        planCost coulombCost π = Estar (densityMeasure ρ)) ∧
      (∀ T₂ T₃ : Rd 3 → Rd 3, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
        mongeCost coulombCost (densityMeasure ρ) T₂ T₃ ≠ Estar (densityMeasure ρ)) ∧
      mongeInf coulombCost (densityMeasure ρ) = Estar (densityMeasure ρ) ∧
      ∃ T₂ T₃ : ℕ → Rd 3 → Rd 3,
        (∀ n, IsPreservingPair (densityMeasure ρ) (T₂ n) (T₃ n)) ∧
        Tendsto (fun n => mongeCost coulombCost (densityMeasure ρ) (T₂ n) (T₃ n)) atTop
          (𝓝 (Estar (densityMeasure ρ))) := sorry

/-- Abstract, third sentence: for every `d ≥ 2` and `s > 0` a smooth identical marginal
(a smooth probability density, no support condition is stated there) with the same
nonattainment and equality-of-infima properties for `c_s` on `ℝ^d`. -/
theorem reading_abstract_sentence3 :
    ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 0 < s →
      ∃ ρ : Rd d → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧ ContDiff ℝ ∞ ρ ∧
        (∃ π, IsCoupling (densityMeasure ρ) π ∧
          planCost (rieszCost s) π = kantorovich (rieszCost s) (densityMeasure ρ)) ∧
        (∀ T₂ T₃ : Rd d → Rd d, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
          mongeCost (rieszCost s) (densityMeasure ρ) T₂ T₃ ≠
            kantorovich (rieszCost s) (densityMeasure ρ)) ∧
        mongeInf (rieszCost s) (densityMeasure ρ) = kantorovich (rieszCost s) (densityMeasure ρ) ∧
        ∃ T₂ T₃ : ℕ → Rd d → Rd d,
          (∀ n, IsPreservingPair (densityMeasure ρ) (T₂ n) (T₃ n)) ∧
          Tendsto (fun n => mongeCost (rieszCost s) (densityMeasure ρ) (T₂ n) (T₃ n)) atTop
            (𝓝 (kantorovich (rieszCost s) (densityMeasure ρ))) := sorry

/-- Theorem thm:riesz. -/
theorem reading_thm_riesz :
    ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 0 < s →
      ∃ ρ : Rd d → ℝ, IsSmoothDensity ρ ∧
        kantorovich (rieszCost s) (densityMeasure ρ) < ⊤ ∧
        (∃ π, IsCoupling (densityMeasure ρ) π ∧
          planCost (rieszCost s) π = kantorovich (rieszCost s) (densityMeasure ρ)) ∧
        (∀ T₂ T₃ : Rd d → Rd d, IsPreservingPair (densityMeasure ρ) T₂ T₃ →
          kantorovich (rieszCost s) (densityMeasure ρ) <
            mongeCost (rieszCost s) (densityMeasure ρ) T₂ T₃) ∧
        mongeInf (rieszCost s) (densityMeasure ρ) =
          kantorovich (rieszCost s) (densityMeasure ρ) ∧
        FiniteCostPairsApproach (rieszCost s) (densityMeasure ρ)
          (kantorovich (rieszCost s) (densityMeasure ρ)) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Value type. Costs, plan costs, Monge costs and both infima are in `ENNReal`. The text's
   `c = +∞` on coincident coordinates is the value `⊤`; it is kept by an explicit `if x = y`
   branch in each pair term, and `ENNReal` addition makes the total cost `⊤` whenever one pair
   coincides. Off the diagonal `1/|x - y|` and `|x - y|^{-s}` have positive base/denominator, so
   neither `x/0` nor `Real.rpow` of a non-positive base is ever used.
2. Integrals of the cost are lower Lebesgue integrals `∫⁻`, never Bochner integrals, so an
   infinite cost is the value `⊤`, as "the inequality permits the left-hand side to be infinite"
   requires; the strict inequality `E_*(μ) < cost` is the order of `ENNReal`, so an infinite
   cost satisfies it whenever `E_*(μ)` is finite.
3. Infima are `ENNReal` infima (`⨅`). The coupling set is nonempty (the product `μ ⊗ μ ⊗ μ`)
   and the admissible pair set is nonempty (`T₂ = T₃ = id`), so neither infimum is an empty
   infimum; an infinite infimum would be the genuine value `⊤`. "`E_*(μ)` is finite" is
   `E_*(μ) < ⊤`.
4. Couplings: probability measures on `Rd d × Rd d × Rd d` (product sigma-algebra, which is the
   Borel sigma-algebra of `(ℝ^d)³` since `ℝ^d` is second countable) whose three coordinate
   pushforwards equal `μ`. The coordinate maps are measurable, so `Measure.map` is the literal
   pushforward.
5. Borel maps: `Measurable T` for the Borel sigma-algebra of `EuclideanSpace ℝ (Fin d)`.
   Pushforward: `Measure.map T μ`, literally `A ↦ μ (T⁻¹ A)` for measurable `T`. The text's
   remark on maps defined only on a full-measure set is not used: the theorems quantify over
   everywhere-defined Borel maps, as printed.
6. Density: `ρ : ℝ^d → ℝ`, `ρ ≥ 0`, `Integrable ρ` stated explicitly (it follows from `C_c^∞`)
   so that `∫ ρ = 1` is a genuine Bochner integral; `C_c^∞` is `ContDiff ℝ ∞` (smooth, the
   `ContDiff` scope `∞`, not analytic) plus `HasCompactSupport`; `√ρ` is `Real.sqrt ∘ ρ`, applied
   to nonnegative values only. `μ = ρ dx` is `volume.withDensity (ofReal ∘ ρ)` with Lebesgue
   measure on `EuclideanSpace ℝ (Fin d)`.
7. "Attained by a coupling": some `π ∈ Π(μ,μ,μ)` has `∫ c dπ = E_*(μ)`.
8. Proposition prop:equal-infima speaks about "the" measure of thm:main, i.e. the constructed
   one; I state it as one existential density having all thm:main properties together with the
   proposition's (rather than for every density satisfying thm:main's conclusion, which would
   be a stronger, different claim).
9. "Pairs with finite cost approach it" (`FiniteCostPairsApproach`): there is a sequence of
   admissible pairs, each with cost `< ⊤`, whose costs tend to the common infimum in `ENNReal`.
   Equivalently (since the infimum is finite): for every positive real `ε` some admissible pair
   has finite cost below the infimum plus `ε`.
10. Abstract, sentence one: "the transport minimum is not attained by any pair" is read as: the
    Kantorovich value is attained by a coupling (it is a minimum) and no admissible pair has
    cost equal to it; finiteness is not stated in the abstract and is not added. Since every
    Monge plan is a coupling, "≠" is equivalent to the strict inequality of thm:main.
11. Abstract, sentence two refers to the same density, so it is stated jointly with sentence
    one; "preserving maps whose costs approach the Kantorovich minimum" is a sequence of
    admissible pairs whose costs converge to it (finiteness of those costs not demanded there,
    unlike in the proposition).
12. Abstract, sentence three ("a smooth identical marginal"): read as a smooth probability
    density on `ℝ^d` (`ρ ≥ 0`, integrable, total mass one, `ContDiff ℝ ∞`) with no support or
    square-root condition, since the abstract states none; thm:riesz gives the stronger
    `C_c^∞` version.
13. The Coulomb cost is defined literally with `1/|x - y|` on `ℝ³`, not as the Riesz cost with
    `s = 1` (they agree). The Riesz sum over `i < j` is written out as its three terms.
14. Theorem thm:riesz: `d` ranges over natural numbers with `2 ≤ d` ("integer `d ≥ 2`"), `s`
    over reals with `0 < s`. Its "the left-hand side may be infinite" is again the `ENNReal`
    reading of the strict inequality.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of O137, "A counterexample to the Monge ansatz for the
three-marginal Coulomb cost". Source used: coulomb/sources/coulomb.tex only.

Setting: Euclidean space R^d (d = 3 for the Coulomb cost). Costs take values in
the extended nonnegative reals, so +infinity is kept as a value, not replaced.
Probability measures are on R^d, couplings on (R^d)^3, and Monge plans are pairs
of Borel self-maps preserving mu.
-/

open Filter Topology MeasureTheory Set

namespace ReaderC

noncomputable section

/-- Euclidean space R^d. -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pair cost |x - y|^(-s) with value +infinity when x = y. Values in ℝ≥0∞. -/
def pairCost (d : ℕ) (s : ℝ) (x y : Ed d) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (dist x y ^ (-s))

/-- Three-marginal cost c(x1, x2, x3) = sum over i < j of pairCost(x_i, x_j).
Coulomb cost: d = 3, s = 1. Any coincidence makes the sum +infinity. -/
def tripleCost (d : ℕ) (s : ℝ) (p : Ed d × Ed d × Ed d) : ENNReal :=
  pairCost d s p.1 p.2.1 + pairCost d s p.1 p.2.2 + pairCost d s p.2.1 p.2.2

/-- The Coulomb cost on (R^3)^3. -/
def coulombCost (p : Ed 3 × Ed 3 × Ed 3) : ENNReal := tripleCost 3 1 p

/-- π is a coupling of μ with itself and itself: a probability measure on
(R^d)^3 whose three coordinate marginals are all μ. -/
def IsCoupling {d : ℕ} (μ : Measure (Ed d)) (π : Measure (Ed d × Ed d × Ed d)) : Prop :=
  IsProbabilityMeasure π ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.1) π = μ ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.2.1) π = μ ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.2.2) π = μ

/-- Kantorovich infimum E_*(mu) = inf over couplings of the integral of the cost,
in ℝ≥0∞. The set of couplings contains the product measure, so the infimum is
over a nonempty set; the integral is a lintegral, so an infinite value stays
infinite. -/
def Estar (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) : ENNReal :=
  ⨅ (π : Measure (Ed d × Ed d × Ed d)) (_ : IsCoupling μ π), ∫⁻ p, tripleCost d s p ∂π

/-- A Borel map T preserving μ: measurable with pushforward equal to μ. The
measurability condition prevents Measure.map (junk zero for non-AE-measurable)
from giving a spurious pushforward. -/
def IsPresMap {d : ℕ} (μ : Measure (Ed d)) (T : Ed d → Ed d) : Prop :=
  Measurable T ∧ Measure.map T μ = μ

/-- Cost of the Monge pair (T2, T3): the lintegral over mu of c(x, T2 x, T3 x). -/
def MongeCost (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) (T2 T3 : Ed d → Ed d) : ENNReal :=
  ∫⁻ x, tripleCost d s (x, T2 x, T3 x) ∂μ

/-- Monge infimum over pairs of preserving Borel maps. The infimum is over a
nonempty index set since (identity, identity) is an admissible pair. -/
def MongeInf (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) : ENNReal :=
  ⨅ (T2 : Ed d → Ed d) (T3 : Ed d → Ed d) (_ : IsPresMap μ T2 ∧ IsPresMap μ T3),
    MongeCost d s μ T2 T3

/-- A smooth compactly supported density rho on R^d with smooth compactly supported
square root, nonnegative, with integral one. -/
structure SmoothDensity (d : ℕ) where
  ρ : Ed d → ℝ
  nonneg : ∀ x, 0 ≤ ρ x
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  compact : HasCompactSupport ρ
  mass : ∫ x, ρ x = 1
  sqrt_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (ρ x))
  sqrt_compact : HasCompactSupport (fun x => Real.sqrt (ρ x))

/-- mu = rho dx on R^d, as a measure. -/
def Mu {d : ℕ} (D : SmoothDensity d) : Measure (Ed d) :=
  volume.withDensity (fun x => ENNReal.ofReal (D.ρ x))

/-- Properties of the theorem thm:main (and thm:riesz, with general d and s):
E_* finite, attained by a coupling, and every pair of preserving Borel maps has
cost strictly greater than E_*; the cost may be infinite. -/
def MainProps (d : ℕ) (s : ℝ) (D : SmoothDensity d) : Prop :=
  Estar d s (Mu D) ≠ ⊤ ∧
  (∃ π : Measure (Ed d × Ed d × Ed d), IsCoupling (Mu D) π ∧
      ∫⁻ p, tripleCost d s p ∂π = Estar d s (Mu D)) ∧
  ∀ T2 T3 : Ed d → Ed d, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
    Estar d s (Mu D) < MongeCost d s (Mu D) T2 T3

/-- Monge infimum equals E_*, every pair strictly greater, and pairs with
finite cost approach the infimum: for every positive epsilon there is a pair of
preserving maps with finite cost and cost less than E_* + epsilon. -/
def InfimaProps (d : ℕ) (s : ℝ) (D : SmoothDensity d) : Prop :=
  MongeInf d s (Mu D) = Estar d s (Mu D) ∧
  (∀ T2 T3 : Ed d → Ed d, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
    Estar d s (Mu D) < MongeCost d s (Mu D) T2 T3) ∧
  (∀ ε : ENNReal, 0 < ε → ∃ T2 T3 : Ed d → Ed d,
    IsPresMap (Mu D) T2 ∧ IsPresMap (Mu D) T3 ∧
    MongeCost d s (Mu D) T2 T3 < ⊤ ∧
    MongeCost d s (Mu D) T2 T3 < Estar d s (Mu D) + ε)

/-- Theorem thm:main: there is a smooth compactly supported density rho with
smooth compactly supported square root, such that E_* is finite, attained by a
coupling, and every pair of preserving Borel maps has strictly larger cost. -/
theorem reader_main : ∃ D : SmoothDensity 3, MainProps 3 1 D := sorry

/-- Proposition prop:equal-infima for the density of thm:main: the Monge infimum
equals E_*, every pair is strictly greater, and pairs with finite cost approach
the infimum. Stated for any density satisfying the properties of thm:main. -/
theorem reader_equal_infima (D : SmoothDensity 3) (hD : MainProps 3 1 D) :
    InfimaProps 3 1 D := sorry

/-- Abstract sentence 1: a smooth compactly supported probability density on R^3,
with a smooth compactly supported square root, for which the three-marginal
Coulomb transport minimum is not attained by any pair of measure-preserving
Borel maps. -/
theorem reader_abstract_1 : ∃ D : SmoothDensity 3,
    ∀ T2 T3 : Ed 3 → Ed 3, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
      MongeCost 3 1 (Mu D) T2 T3 ≠ Estar 3 1 (Mu D) := sorry

/-- Abstract sentence 2: the Monge and Kantorovich infima agree, and preserving
maps are constructed whose costs approach the Kantorovich minimum. Stated as
the infimum equality and the approach property (the approach property is the
ε-form of InfimaProps). -/
theorem reader_abstract_2 : ∃ D : SmoothDensity 3,
    MongeInf 3 1 (Mu D) = Estar 3 1 (Mu D) ∧
    (∀ ε : ENNReal, 0 < ε → ∃ T2 T3 : Ed 3 → Ed 3,
      IsPresMap (Mu D) T2 ∧ IsPresMap (Mu D) T3 ∧
      MongeCost 3 1 (Mu D) T2 T3 < Estar 3 1 (Mu D) + ε) := sorry

/-- Theorem thm:riesz: for every integer d >= 2 and real s > 0, there is a density
rho on R^d with the properties of thm:main for the Riesz cost c_s, and the
infimum equality with approach. -/
theorem reader_riesz : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 0 < s →
    ∃ D : SmoothDensity d, MainProps d s D ∧ InfimaProps d s D := sorry

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O137)

1. Cost type and infinity. The cost is ENNReal-valued (ℝ≥0∞). Each pair cost is
   pairCost: +infinity when two points coincide (the "if x = y then ⊤" branch),
   otherwise ofReal(dist^(-s)). The triple cost is the sum of the three pair costs,
   so any coincidence gives +infinity. The Coulomb cost is the case d = 3, s = 1,
   where dist^(-1) = 1/|x - y|. The junk of Real.rpow at 0 (0^(-s) = 0 in Mathlib)
   is avoided by the explicit ⊤ branch.

2. Couplings. Pi(mu, mu, mu) is the set of probability measures on (R^d)^3 with
   the three coordinate marginals equal to mu. Marginals use Measure.map with the
   projection maps (measurable, so no junk zero). The product measure is a coupling,
   so the set is nonempty.

3. E_*(mu) is an infimum in ℝ≥0∞ over couplings of the lintegral of the cost. The
   infimum is over a nonempty set; an infinite lintegral is an honest value ⊤, not
   0. The finiteness claim "E_* finite" is E_* ≠ ⊤.

4. Monge plans. A Borel map T is required to be Measurable, and its pushforward
   Measure.map T mu must equal mu. The measurability conjunct is needed because
   Measure.map of a non-AE-measurable map is the zero measure (a junk value), so
   without it the pushforward condition would be vacuous for bad maps. Monge
   pairs are (T2, T3) with both preserving mu. The Monge infimum (MongeInf) is
   over a nonempty set: the identity pair is admissible.
   The coupling (Id, T2, T3)_# mu is not written separately; the cost of the Monge
   pair is written directly as the lintegral over mu of c(x, T2 x, T3 x), which is
   the same thing (the pushforward of mu under x ↦ (x, T2 x, T3 x) integrated
   against c).

5. Density. mu = rho dx is Measure via withDensity of ENNReal.ofReal(rho). The
   conditions rho >= 0, integral one, rho in C_c^infinity, and sqrt(rho) in
   C_c^infinity are fields of SmoothDensity. The integral is a Bochner integral of a
   compactly supported continuous function, so integrability holds and it is not a
   junk integral.

6. "Pairs with finite cost approach it." Read as the epsilon form: for every
   epsilon > 0 in ℝ≥0∞ there is a pair of preserving Borel maps with finite cost
   that is less than E_* + epsilon (InfimaProps third conjunct). The
   sequential form (a sequence of finite-cost pairs whose costs converge to E_*) is
   equivalent for ℝ≥0∞ values, but not written separately.

7. The abstract's sentences. Sentence 1: non-attainment by any pair of preserving
   Borel maps, written as MongeCost ≠ Estar. Sentence 2: the infima agree and
   preserving maps approach the Kantorovich minimum. The abstract has a third
   sentence about d >= 2 and s > 0; this is the thm:riesz claim and is not repeated.
   Each abstract sentence is an existential over the density (the abstract says we
   construct the density).

8. Theorem thm:main. The existential is over a SmoothDensity 3 satisfying MainProps
   with d = 3 and s = 1. The cost is tripleCost 3 1, the Coulomb cost. Both the
   existence of the density and the properties are in one ∃.

9. Proposition prop:equal-infima is stated for any density D satisfying MainProps
   (the density of thm:main) with InfimaProps as conclusion. "The probability measure
   mu of Theorem" is read as the measure of such a density.

10. Theorem thm:riesz: for every integer d >= 2 and real s > 0, the existence of a
    density with MainProps (E_s finite, attained, strict) and InfimaProps (infima
    equal, approach). The left-hand side can be infinite (the costs are ℝ≥0∞).
    The parameter s is real and positive as printed.

11. Smoothness and the Euclidean norm. ContDiff with order infinity is written as
    (⊤ : ℕ∞). The norm on EuclideanSpace is the Euclidean one, and dist is the
    Euclidean distance, as the excerpt's |·| is the Euclidean norm.

12. Not written: the History paragraph, the remark about the Monge or co-motion
    ansatz in DFT, and the sentence about symmetrizations (permutation averaging
    preserves marginals and cost). The symmetrization sentence is a consequence the
    excerpt describes, not a numbered claim.
-/

end WrapC
