import Mathlib

/-!
Blind reading C of O139: sharp one-third stability of Brenier maps.

Setting: Euclidean space `Rd d = EuclideanSpace ℝ (Fin d)`, Lebesgue measure `volume`, measures are
`MeasureTheory.Measure`, values of W₂ and of L² distances live in `ℝ≥0∞` (no junk negative or
truncated values). Statements and conventions are described in the comment block after the code.
-/

namespace ReaderC

open MeasureTheory
open scoped ENNReal NNReal

/-- Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The uniform probability measure `ρ = 1_K / |K| dx`. For a compact set with nonempty interior the
volume `|K|` is positive and finite, so no division by zero occurs. -/
noncomputable def unifK (K : Set (Rd d)) : Measure (Rd d) :=
  (volume K)⁻¹ • volume.restrict K

/-- `Prob(Y)`: Borel probability measures supported on `Y`, read as `μ(Yᶜ) = 0`. -/
def ProbOn (Y : Set (Rd d)) : Set (Measure (Rd d)) :=
  {μ | IsProbabilityMeasure μ ∧ μ Yᶜ = 0}

/-- Couplings `Π(μ, ν)`: probability measures on `ℝ^d × ℝ^d` with marginals `μ` and `ν`.
Marginals are taken by `Measure.map` along the (measurable) coordinate projections, so no junk value arises. -/
def Couplings (μ ν : Measure (Rd d)) : Set (Measure (Rd d × Rd d)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- `W₂(μ, ν) = (inf_{π ∈ Π(μ,ν)} ∫ |y - z|² dπ)^{1/2}` in `ℝ≥0∞`. The integrand uses `edist`, and the
infimum is over couplings, which is never empty for probability measures (product coupling).
The square root is `ENNReal.rpow` with exponent `1/2`. -/
noncomputable def W2 (μ ν : Measure (Rd d)) : ℝ≥0∞ :=
  (⨅ π ∈ Couplings μ ν, ∫⁻ p, edist p.1 p.2 ^ 2 ∂π) ^ (1 / 2 : ℝ)

/-- Quadratic cost `∫ |x - T x|² dρ(x)` in `ℝ≥0∞`. -/
noncomputable def cost (ρ : Measure (Rd d)) (T : Rd d → Rd d) : ℝ≥0∞ :=
  ∫⁻ x, edist x (T x) ^ 2 ∂ρ

/-- `T` pushes `ρ` to `μ`: `T` is measurable (so that `Measure.map` is the honest pushforward) and `T_#ρ = μ`. -/
def IsPushTo (ρ μ : Measure (Rd d)) (T : Rd d → Rd d) : Prop :=
  Measurable T ∧ Measure.map T ρ = μ

/-- `T` is an optimal transport map from `ρ` to `μ`: it pushes `ρ` to `μ` and has least cost among
all measurable maps pushing `ρ` to `μ`. The excerpt's uniqueness up to a ρ-null set is NOT asserted
here: the estimate below quantifies over every optimal map. -/
def IsOptMap (ρ μ : Measure (Rd d)) (T : Rd d → Rd d) : Prop :=
  IsPushTo ρ μ T ∧ ∀ S : Rd d → Rd d, IsPushTo ρ μ S → cost ρ T ≤ cost ρ S

/-- `‖T - S‖_{L²(ρ)} = (∫ |T x - S x|² dρ)^{1/2}` in `ℝ≥0∞` (no Bochner integral, so no junk for non-integrable data). -/
noncomputable def L2dist (ρ : Measure (Rd d)) (T S : Rd d → Rd d) : ℝ≥0∞ :=
  (∫⁻ x, edist (T x) (S x) ^ 2 ∂ρ) ^ (1 / 2 : ℝ)

/-- A measure with exactly three atoms: `μ = Σ_i w_i δ_{a_i}` with distinct atoms and positive masses summing to one. -/
def IsThreeAtom (μ : Measure (Rd d)) : Prop :=
  ∃ a : Fin 3 → Rd d, Function.Injective a ∧
    ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      μ = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

/-- The cube `[-1, 1]^d`. -/
def cubeSet (d : ℕ) : Set (Rd d) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Theorem main:stability. For every compact convex `K` with nonempty interior and every nonempty compact `Y`
there is a finite constant `C` such that for all `μ, ν ∈ Prob(Y)` and all optimal maps `T` (for `μ`) and
`S` (for `ν`), `‖T - S‖_{L²(ρ)} ≤ C W₂(μ, ν)^{1/3}`. The constant is therefore uniform over targets
supported in the fixed compact set `Y`. -/
theorem reading_stability (hd : 2 ≤ d) (K Y : Set (Rd d))
    (hK : IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty)
    (hY : IsCompact Y ∧ Y.Nonempty) :
    ∃ C : ℝ≥0, ∀ μ ∈ ProbOn Y, ∀ ν ∈ ProbOn Y, ∀ T S : Rd d → Rd d,
      IsOptMap (unifK K) μ T → IsOptMap (unifK K) ν S →
        L2dist (unifK K) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 3 : ℝ) := sorry

/-- "The exponent 1/3 cannot be replaced by any larger exponent in general, even for K = Y = [-1,1]^d and targets
with exactly three atoms." Read: for every exponent `β > 1/3` and every constant `C`, there are two three-atom
targets `μ, ν` in `Prob(cube)` with optimal maps `T` and `S` such that `C W₂(μ,ν)^β < ‖T - S‖_{L²(ρ)}`. -/
theorem reading_sharp (hd : 2 ≤ d) (β : ℝ) (hβ : 1 / 3 < β) (C : ℝ≥0) :
    ∃ μ ν : Measure (Rd d), μ ∈ ProbOn (cubeSet d) ∧ ν ∈ ProbOn (cubeSet d) ∧
      IsThreeAtom μ ∧ IsThreeAtom ν ∧
      ∃ T S : Rd d → Rd d, IsOptMap (unifK (cubeSet d)) μ T ∧ IsOptMap (unifK (cubeSet d)) ν S ∧
        (C : ℝ≥0∞) * W2 μ ν ^ β < L2dist (unifK (cubeSet d)) T S := sorry

/-- The disproof of Letrouit's conjectured uniform square-root estimate on a fixed cube by three-atom targets:
there is no finite constant `C` with `‖T - S‖_{L²(ρ)} ≤ C W₂^{1/2}` for all three-atom targets `μ, ν` in
`Prob(cube)` and all optimal maps (for `K = Y = [-1,1]^d`). -/
theorem reading_letrouit_disproof (hd : 2 ≤ d) :
    ¬ ∃ C : ℝ≥0, ∀ μ ν : Measure (Rd d), μ ∈ ProbOn (cubeSet d) → ν ∈ ProbOn (cubeSet d) →
      IsThreeAtom μ → IsThreeAtom ν → ∀ T S : Rd d → Rd d,
        IsOptMap (unifK (cubeSet d)) μ T → IsOptMap (unifK (cubeSet d)) ν S →
          L2dist (unifK (cubeSet d)) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 2 : ℝ) := sorry

/-
Ambiguities and choices (reading C, O139):
1. Space and measure: `Rd d = EuclideanSpace ℝ (Fin d)` with `volume`. `d ≥ 2` is a hypothesis of each claim
   that needs it. `K` is any compact convex set with nonempty interior; `ρ = unifK K = (volume K)⁻¹ • volume.restrict K`.
   Volume is positive and finite for these K, so the normalization is not junk.
2. `Prob(Y)` is `ProbOn Y = {μ | IsProbabilityMeasure μ ∧ μ Yᶜ = 0}`. "Supported on Y" is read as μ(Yᶜ) = 0
   (Yᶜ is open for compact Y, so measurable). Y is compact nonempty.
3. Couplings `Couplings μ ν` are probability measures on the product with marginals μ and ν, given by
   `Measure.map Prod.fst` and `Measure.map Prod.snd`. These maps are measurable, so `map` is honest pushforward.
4. W₂: `W2 μ ν = (⨅ π ∈ Couplings μ ν, ∫⁻ edist(y,z)^2 dπ)^(1/2)` in `ℝ≥0∞`. Integrand is an lintegral in
   `ℝ≥0∞`, so infinite values are allowed and there is no Bochner junk. The infimum is over a nonempty set
   (product coupling), so no `⊤` artifact. The exponent `1/2` is `ENNReal.rpow` on `ℝ≥0∞`. Compact supports
   give finite values; the statement is consistent with the excerpt's `W₂` for compactly supported measures.
5. Optimal maps: `IsOptMap ρ μ T` says `T` measurable, `T_#ρ = μ`, and `T` minimizes `∫|x - S x|² dρ`
   among all measurable `S` with `S_#ρ = μ`. The excerpt says the optimal map is unique up to a ρ-null set and
   that it is a gradient of a convex potential (Brenier). I do NOT assert existence or uniqueness as a
   separate claim; every theorem quantifies over the optimal maps `T` and `S` that are given. Existence of an
   optimal map is therefore a hypothesis-like assumption: the sharpness theorem asserts the existence of
   optimal maps for its witnesses, and the estimate is vacuous for targets without optimal maps.
6. L² distance: `L2dist ρ T S = (∫⁻ edist(T x, S x)^2 dρ)^(1/2)` in `ℝ≥0∞`. Maps are arbitrary `Rd d → Rd d`
   (defined everywhere); only ρ-a.e. values matter.
7. Estimate (`reading_stability`): "for every K, Y a finite constant C(K, Y)" is read as the existential `∃ C : ℝ≥0`
   placed after K and Y, with `(C : ℝ≥0∞)` multiplying. "Finite" is built in by `ℝ≥0`. The abstract's
   "the constant is uniform over all targets supported in a fixed compact set" is the same quantifier order:
   C depends on K and Y only, not on μ, ν, T, S.
8. Sharpness (`reading_sharp`): I read "cannot be replaced by any larger exponent in general, even for K = Y = cube
   and targets with exactly three atoms" as: for every `β > 1/3` and every constant `C : ℝ≥0`, there exist two
   three-atom targets `μ, ν` in `Prob(cube)` with optimal maps violating `‖T - S‖ ≤ C W₂^β`, i.e. with
   `C W₂^β < ‖T - S‖`. The quantifiers are "for every larger exponent and every constant, some pair violates it".
   The dimension `d ≥ 2` is fixed and arbitrary.
9. "Exactly three atoms": `IsThreeAtom μ` says `μ = Σ_{i<3} w_i δ_{a_i}` with distinct atoms `a_i`, positive weights
   `w_i` and total mass 1. Distinct atoms and positive weights give exactly three atoms.
10. Letrouit's disproof: `reading_letrouit_disproof` says there is no uniform constant for the exponent `1/2` over
    three-atom targets in `Prob(cube)`. This follows from `reading_sharp` for `β = 1/2`, but is stated separately
    as the abstract's sentence.
11. The cube is `cubeSet d = {x | ∀ i, x i ∈ [-1, 1]}` as a subset of `Rd d` (coordinates `x i`).
12. Smoothness and strict convexity are not assumed; the constant `C(K, Y)` is existential, and the abstract's
    "explicit admissible constant" (in `Cref gradient:finite`) is not represented.
-/

end ReaderC
