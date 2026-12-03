import Mathlib

/-!
# Reader A: O139, sharp one-third stability of Brenier maps

Blind reading of `brenier/sources/brenier.tex`.

The ambient space is `EuclideanSpace ℝ (Fin d)` with its Borel sigma-algebra and Lebesgue
measure `volume`. All transport costs, the Wasserstein distance and the `L²(ρ)` distance between
maps are lower Lebesgue integrals and infima in `ℝ≥0∞`, so no Bochner integral and no real
infimum is used; the roots are `ENNReal` powers with positive exponents.
-/

namespace ReaderA

open MeasureTheory ENNReal
open scoped NNReal

variable {d : ℕ}

/-- `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A compact convex set with nonempty interior. -/
def IsConvexBody (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The uniform probability measure `ρ = 1_K / |K| dx`. For a convex body, `0 < |K| < ∞`, so the
normalizing factor is neither `0` nor `⊤`. -/
noncomputable def uniformOn (K : Set (E d)) : Measure (E d) :=
  (volume K)⁻¹ • volume.restrict K

/-- `μ ∈ Prob(Y)`: a Borel probability measure supported on `Y` (i.e. `μ(ℝ^d ∖ Y) = 0`; for a
closed `Y` this is `supp μ ⊆ Y`). -/
def IsProbOn (Y : Set (E d)) (μ : Measure (E d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Yᶜ = 0

/-- `Π(μ, ν)`: probability measures on `ℝ^d × ℝ^d` with marginals `μ` and `ν`. -/
def Couplings (μ ν : Measure (E d)) : Set (Measure (E d × E d)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- `W₂(μ, ν) = inf_{π ∈ Π(μ,ν)} (∫ |y - z|² dπ)^{1/2}`, in `ℝ≥0∞`. -/
noncomputable def W2 (μ ν : Measure (E d)) : ℝ≥0∞ :=
  ⨅ π ∈ Couplings μ ν, (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ)

/-- Quadratic transport cost `∫_K |x - T(x)|² dρ(x)` of a map `T`. -/
noncomputable def cost (ρ : Measure (E d)) (T : E d → E d) : ℝ≥0∞ :=
  ∫⁻ x, ‖x - T x‖ₑ ^ 2 ∂ρ

/-- `T` is a quadratic optimal transport map from `ρ` to `μ`: a measurable map with `T_# ρ = μ`
whose cost is minimal among all measurable maps pushing `ρ` to `μ`. -/
def IsOTMap (ρ μ : Measure (E d)) (T : E d → E d) : Prop :=
  Measurable T ∧ ρ.map T = μ ∧
    ∀ S : E d → E d, Measurable S → ρ.map S = μ → cost ρ T ≤ cost ρ S

/-- `‖T - S‖_{L²(ρ)}`, in `ℝ≥0∞`. -/
noncomputable def L2dist (ρ : Measure (E d)) (T S : E d → E d) : ℝ≥0∞ :=
  (∫⁻ x, ‖T x - S x‖ₑ ^ 2 ∂ρ) ^ (1 / 2 : ℝ)

/-- The cube `[-1, 1]^d`. -/
def cube (d : ℕ) : Set (E d) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- `μ` has exactly three atoms: `μ = m₀ δ_{y₀} + m₁ δ_{y₁} + m₂ δ_{y₂}` with distinct sites and
positive masses. -/
def HasExactlyThreeAtoms (μ : Measure (E d)) : Prop :=
  ∃ (y : Fin 3 → E d) (m : Fin 3 → ℝ≥0), Function.Injective y ∧ (∀ i, 0 < m i) ∧
    μ = ∑ i, (m i : ℝ≥0∞) • Measure.dirac (y i)

/-! ## Claims -/

/-- The excerpt: for every target `μ ∈ Prob(Y)` the optimal map `T_μ` exists and is unique up to a
`ρ`-null set. -/
theorem reading_ot_map_exists_unique (hd : 2 ≤ d) (K Y : Set (E d)) (hK : IsConvexBody K)
    (hY : IsCompact Y) (hYne : Y.Nonempty) (μ : Measure (E d)) (hμ : IsProbOn Y μ) :
    (∃ T, IsOTMap (uniformOn K) μ T) ∧
      ∀ T S, IsOTMap (uniformOn K) μ T → IsOTMap (uniformOn K) μ S → T =ᵐ[uniformOn K] S := sorry

/-- Theorem main:stability, the estimate: for every `K, Y` there is a finite constant `C(K, Y)`
with `‖T_μ - T_ν‖_{L²(ρ)} ≤ C(K, Y) W₂(μ, ν)^{1/3}` for all `μ, ν ∈ Prob(Y)` (for every choice
of the optimal maps). -/
theorem reading_main_stability (hd : 2 ≤ d) (K Y : Set (E d)) (hK : IsConvexBody K)
    (hY : IsCompact Y) (hYne : Y.Nonempty) :
    ∃ C : ℝ≥0, ∀ μ ν : Measure (E d), IsProbOn Y μ → IsProbOn Y ν →
      ∀ T S : E d → E d, IsOTMap (uniformOn K) μ T → IsOTMap (uniformOn K) ν S →
        L2dist (uniformOn K) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 3 : ℝ) := sorry

/-- Theorem main:stability, sharpness: for every `d ≥ 2`, every exponent `α > 1/3` and every
finite constant `C`, with `K = Y = [-1,1]^d` there are two targets on the cube, each with exactly
three atoms, whose optimal maps exist and violate `‖T_μ - T_ν‖ ≤ C W₂(μ, ν)^α`. -/
theorem reading_main_sharpness (hd : 2 ≤ d) (α : ℝ) (hα : 1 / 3 < α) (C : ℝ≥0) :
    ∃ μ ν : Measure (E d), IsProbOn (cube d) μ ∧ IsProbOn (cube d) ν ∧
      HasExactlyThreeAtoms μ ∧ HasExactlyThreeAtoms ν ∧
      (∃ T, IsOTMap (uniformOn (cube d)) μ T) ∧ (∃ S, IsOTMap (uniformOn (cube d)) ν S) ∧
      ∀ T S : E d → E d, IsOTMap (uniformOn (cube d)) μ T → IsOTMap (uniformOn (cube d)) ν S →
        (C : ℝ≥0∞) * W2 μ ν ^ α < L2dist (uniformOn (cube d)) T S := sorry

/-- Abstract, first two sentences: for the uniform measure on a convex body in `ℝ^d`, `d ≥ 2`,
optimal maps are one-third Hölder in `L²(ρ)` with respect to `W₂` of the targets, with a constant
uniform over all targets supported in a fixed compact set. -/
theorem reading_abstract_holder_uniform (hd : 2 ≤ d) (K : Set (E d)) (hK : IsConvexBody K)
    (Y : Set (E d)) (hY : IsCompact Y) :
    ∃ C : ℝ≥0, ∀ μ ν : Measure (E d), IsProbOn Y μ → IsProbOn Y ν →
      ∀ T S : E d → E d, IsOTMap (uniformOn K) μ T → IsOTMap (uniformOn K) ν S →
        L2dist (uniformOn K) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 3 : ℝ) := sorry

/-- Abstract: "the exponent is optimal": no exponent `α > 1/3` admits such a uniform constant,
already for one convex body and one compact set (the cube). -/
theorem reading_abstract_exponent_optimal (hd : 2 ≤ d) (α : ℝ) (hα : 1 / 3 < α) :
    ∃ K Y : Set (E d), IsConvexBody K ∧ IsCompact Y ∧ Y.Nonempty ∧
      ¬ ∃ C : ℝ≥0, ∀ μ ν : Measure (E d), IsProbOn Y μ → IsProbOn Y ν →
        ∀ T S : E d → E d, IsOTMap (uniformOn K) μ T → IsOTMap (uniformOn K) ν S →
          L2dist (uniformOn K) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ α := sorry

/-- Abstract, last sentence: a three-atom family on a fixed cube disproves a uniform square-root
estimate: on `K = Y = [-1,1]^d` there is no finite `C` with `‖T_μ - T_ν‖ ≤ C W₂(μ, ν)^{1/2}` for
all three-atom targets `μ, ν` on the cube. -/
theorem reading_abstract_no_sqrt (hd : 2 ≤ d) :
    ¬ ∃ C : ℝ≥0, ∀ μ ν : Measure (E d), IsProbOn (cube d) μ → IsProbOn (cube d) ν →
      HasExactlyThreeAtoms μ → HasExactlyThreeAtoms ν →
      ∀ T S : E d → E d, IsOTMap (uniformOn (cube d)) μ T → IsOTMap (uniformOn (cube d)) ν S →
        L2dist (uniformOn (cube d)) T S ≤ (C : ℝ≥0∞) * W2 μ ν ^ (1 / 2 : ℝ) := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Space and measures. `ℝ^d` is `EuclideanSpace ℝ (Fin d)` (Euclidean norm `|·|`), with Borel
   sets and Lebesgue measure `volume`. `ρ = (volume K)⁻¹ • volume.restrict K`. For a compact
   convex `K` with nonempty interior, `0 < volume K < ⊤`, so the inverse is a genuine positive
   real and `ρ` is a probability measure (no junk inverse of `0` or `⊤`). `d ≥ 2` is a hypothesis
   `2 ≤ d` on every theorem (the abstract says `d ≥ 2`).

2. `Prob(Y)`: `IsProbabilityMeasure μ ∧ μ Yᶜ = 0`. Since `Y` is compact (closed) and `ℝ^d` is
   second countable, this is equivalent to "support of `μ` contained in `Y`". "Borel" is
   automatic: measures on `E d` are defined on its Borel sigma-algebra.

3. Couplings `Π(μ, ν)`: probability measures `π` on `E d × E d` (product sigma-algebra, which is
   the Borel one here) with `π.map Prod.fst = μ`, `π.map Prod.snd = ν`.

4. `W₂` is the infimum in `ℝ≥0∞` over `Π(μ, ν)` of `(∫⁻ |y - z|² dπ)^{1/2}` (ENNReal power with
   positive exponent; the square root is taken inside the infimum, as printed). `Π(μ, ν)` is never
   empty for probability measures (the product coupling), so the infimum is not the junk `⊤` of
   an empty infimum; for `μ, ν` supported in a compact `Y` the product coupling has finite cost,
   so `W₂ < ⊤`. Hence in the estimates the right-hand side is never `⊤` (and the constant
   `C : ℝ≥0` is finite by type), so the inequalities are not trivially true.

5. `T_μ`. I do not pick a map. `IsOTMap ρ μ T` says: `T` measurable, `T_# ρ = μ` (`ρ.map T = μ`),
   and the cost `∫⁻ |x - T x|² dρ` is `≤` that of any measurable `S` with `S_# ρ = μ`. The cost is
   a lower integral in `ℝ≥0∞` (no Bochner junk); it is finite for `T_μ` because `T_μ` lands in the
   bounded `Y` a.e. Every estimate quantifies over all optimal maps of `μ` and of `ν`; since they
   are unique `ρ`-a.e. and the `L²(ρ)` distance only depends on `ρ`-a.e. classes, this is the
   same as speaking of "the" map `T_μ`. To prevent this from being vacuous, existence and
   `ρ`-a.e. uniqueness are stated separately (`reading_ot_map_exists_unique`, as the excerpt
   asserts), and the sharpness statement asserts existence for its targets explicitly.
   Measurability: "measurable map" read as Borel `Measurable`; the minimization is over
   measurable maps.

6. `‖T_μ - T_ν‖_{L²(ρ)}` is `(∫⁻ |T x - S x|² dρ)^{1/2}` in `ℝ≥0∞`; no integrability side
   condition is needed and no junk integral arises.

7. Main estimate: "for every `K, Y` as above there is a finite constant `C(K, Y)`" is
   `∃ C : ℝ≥0` after fixing `d, K, Y`, before quantifying over `μ, ν`; so `C` depends only on
   `d, K, Y` (dependence on `d` is implicit since `K ⊂ ℝ^d`). `W₂^{1/3}` is the `ℝ≥0∞` power.

8. Sharpness. "The exponent 1/3 cannot be replaced by any larger exponent in general, even for
   `K = Y = [-1,1]^d` and targets with exactly three atoms" is read as: for each `d ≥ 2`, every
   real `α > 1/3` and every finite `C ≥ 0`, there are two targets in `Prob([-1,1]^d)`, each with
   exactly three atoms (distinct sites, positive masses; total mass one by `IsProbOn`), such that
   for (all, and there exist) optimal maps `T, S`: `C W₂^α < ‖T - S‖`. The pair may depend on
   `α` and `C`. I read "in general" as "for each `d ≥ 2`" (the cube in every dimension); a weaker
   reading would only claim some dimension. "Exactly three atoms" is read as the measure being a
   sum of three Dirac masses at distinct points with positive weights.

9. Abstract. Sentence 1-2 (Hölder in `L²(ρ)` w.r.t. `W₂`, constant uniform over targets in a fixed
   compact set): same content as the main estimate, stated with `C` chosen before all targets in
   `Prob(Y)`; I dropped `Y.Nonempty` there since for empty `Y` the statement is vacuous.
   "The exponent is optimal": for each `α > 1/3` there is a body and compact set (the cube) for
   which no uniform constant exists. Sentence 3 (Letrouit's conjectured uniform square-root
   estimate is disproved by a three-atom family on a fixed cube): the conjecture's exact form is
   not in the excerpt; I read it as the exponent-`1/2` estimate with a constant depending only on
   `K, Y`, and state its negation already restricted to three-atom targets on `K = Y = [-1,1]^d`
   (a stronger negation than over all targets).

10. Junk values avoided: no Bochner integrals (lower integrals in `ℝ≥0∞`), no real `sInf`
   (`ℝ≥0∞` infimum over a nonempty set), no `Real.rpow` of negative bases (ENNReal powers with
   positive exponents only; `0 ^ α = 0` for `α > 0` is the correct value), no division by zero
   (`(volume K)⁻¹` with `0 < volume K < ⊤`), no `toReal`.
-/
