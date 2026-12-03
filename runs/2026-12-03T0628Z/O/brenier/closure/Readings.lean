import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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

end WrapC
