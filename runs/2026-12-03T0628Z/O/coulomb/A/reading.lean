import Mathlib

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
