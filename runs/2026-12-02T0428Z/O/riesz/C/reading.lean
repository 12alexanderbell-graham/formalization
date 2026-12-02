import Mathlib

/-!
# Reading C of O82: Riesz transforms and uniform rectifiability in higher codimension

Source: riesz/sources/excerpts.tex (abstract, the first definition, the second
definition, the Riesz bound labelled two, and the main theorem).
-/

open MeasureTheory Metric Set

noncomputable section

namespace ReaderC

/-- Euclidean space R^d. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Radon measure on R^d: a Borel measure finite on compacts and regular. -/
def IsRadonRd {d : ℕ} (μ : Measure (Rd d)) : Prop :=
  μ.Regular

/-- Support of μ, the set E of the text. -/
def supportSet {d : ℕ} (μ : Measure (Rd d)) : Set (Rd d) :=
  Measure.support μ

/-- Admissible radii: 0 < r ≤ D_E, where D_E = diam E in [0, ∞]. -/
def Admissible {d : ℕ} (E : Set (Rd d)) (r : ℝ) : Prop :=
  0 < r ∧ ENNReal.ofReal r ≤ Metric.ediam E

/-- n-Ahlfors–David regularity with constant C_AD (Definition 1.1). -/
def IsAhlforsDavid {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) (C_AD : ℝ) : Prop :=
  1 ≤ C_AD ∧
    ∀ x ∈ supportSet μ, ∀ r : ℝ, Admissible (supportSet μ) r →
      ENNReal.ofReal (C_AD⁻¹ * r ^ n) ≤ μ (ball x r) ∧
        μ (ball x r) ≤ ENNReal.ofReal (C_AD * r ^ n)

/-- The kernel K_n(z) = z / |z|^(n+1). At z = 0 Lean gives 0; the text never
evaluates the kernel at 0 because the truncation removes |x - y| ≤ ε. -/
def kern (d n : ℕ) (z : Rd d) : Rd d :=
  (‖z‖ ^ (n + 1))⁻¹ • z

/-- The hard truncation R_{μ,ε} f(x) = ∫_{|x-y|>ε} K_n(x-y) f(y) dμ(y).
Real-valued f, R^d-valued result. Lean's integral is 0 for non-integrable
integrands, so integrability is asserted separately in `BoundedRiesz`. -/
def truncRiesz {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) (ε : ℝ) (f : Rd d → ℝ)
    (x : Rd d) : Rd d :=
  ∫ y, Set.indicator {z : Rd d | ε < dist x z}
      (fun z => f z • kern d n (x - z)) y ∂μ

/-- The integrand of the truncation is integrable, for every x, f and ε. -/
def TruncIntegrable {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) (ε : ℝ) (f : Rd d → ℝ) : Prop :=
  ∀ x : Rd d, Integrable
    (fun y => Set.indicator {z : Rd d | ε < dist x z} (fun z => f z • kern d n (x - z)) y) μ

/-- Bounded on L²(μ) with bound C_R (the text's bound (2)): for every real f in L²(μ)
and every ε > 0, the truncations are absolutely convergent, define an L² function,
and satisfy ‖R f‖_{L²(μ; R^d)} ≤ C_R ‖f‖_{L²(μ)}. -/
def BoundedRiesz {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) (C_R : ℝ) : Prop :=
  ∀ f : Rd d → ℝ, MemLp f 2 μ → ∀ ε : ℝ, 0 < ε →
    TruncIntegrable μ n ε f ∧
    MemLp (truncRiesz μ n ε f) 2 μ ∧
    eLpNorm (truncRiesz μ n ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ

/-- Uniform n-rectifiability with explicit constants θ and M (Definition 1.2):
for every x in E and every admissible r there is an M-Lipschitz g from the ball
B_{R^n}(0, r) into R^d with μ(B(x, r) ∩ g(B_{R^n}(0, r))) ≥ θ r^n. -/
def IsURWith {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) (θ : ℝ) (M : NNReal) : Prop :=
  ∀ x ∈ supportSet μ, ∀ r : ℝ, Admissible (supportSet μ) r →
    ∃ g : Rd n → Rd d,
      LipschitzOnWith M g (ball (0 : Rd n) r) ∧
        ENNReal.ofReal (θ * r ^ n) ≤ μ (ball x r ∩ g '' ball (0 : Rd n) r)

/-- Uniform n-rectifiability: there exist θ > 0 and M < ∞ with `IsURWith`. -/
def IsUniformlyRectifiable {d : ℕ} (μ : Measure (Rd d)) (n : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ M : NNReal, IsURWith μ n θ M

/-- Theorem 1.3, with the quantifiers made explicit: for all d, n, C_AD, C_R with
4 ≤ d, 2 ≤ n and n ≤ d - 2 (written n + 2 ≤ d to avoid ℕ subtraction), there are
θ > 0 and M such that every Radon measure on R^d that is n-Ahlfors–David regular
with constant C_AD and satisfies the Riesz bound with constant C_R is uniformly
n-rectifiable with constants θ and M. Thus θ and M depend only on d, n, C_AD, C_R. -/
theorem reading_theorem_1_3 :
    ∀ (d n : ℕ) (C_AD C_R : ℝ), 4 ≤ d → 2 ≤ n → n + 2 ≤ d →
      ∃ θ : ℝ, ∃ M : NNReal, 0 < θ ∧
        ∀ μ : Measure (Rd d), IsRadonRd μ → IsAhlforsDavid μ n C_AD →
          BoundedRiesz μ n C_R → IsURWith μ n θ M := by
  sorry

end ReaderC

end

/-
## Comment block: ambiguities and choices

1. Radon measure: "Borel, finite on compacts and regular" is encoded as
   `Measure.Regular μ`, which in Mathlib extends `IsFiniteMeasureOnCompacts`
   and `OuterRegular`. Measurable structure is Mathlib's Borel σ-algebra on
   `EuclideanSpace ℝ (Fin d)`.
2. Support E = supp μ is `Measure.support μ`.
3. D_E = diam E is `EMetric.diam E : ℝ≥0∞`, so unbounded E gives ∞ and
   E = ∅ gives 0 (as in the text). Radii are real and positive; the admissibility
   test `ENNReal.ofReal r ≤ D_E` avoids any real-valued diameter junk
   (`Metric.diam` returns 0 for unbounded sets, which is why it was not used).
   With E = ∅ there are no admissible radii, so AD holds vacuously, as the text says.
4. Ahlfors–David: C_AD is a real with `1 ≤ C_AD` (text: C_AD ≥ 1). Powers
   r ^ n use Lean's Monoid power with n : ℕ, and r > 0, so no rpow junk. The
   inequalities are stated in ℝ≥0∞ via `ENNReal.ofReal` of nonnegative reals,
   so no truncation of negative values happens.
5. Kernel: K_n(z) = z / |z|^(n+1) written as (‖z‖^(n+1))⁻¹ • z. The value at
   z = 0 is junk (0 in Lean); it is never reached inside the truncation,
   where |x - y| > ε > 0.
6. Hard truncation: the integral is over {z : ε < dist x z}, the text's
   |x - y| > ε, with the integrand f(y) K_n(x - y) (real f times vector kernel).
   Because Bochner `∫` returns 0 for non-integrable integrands, the separate
   predicate `TruncIntegrable` requires absolute convergence for every x, and
   the text's sentence "the integrals are absolutely convergent for every x
   and every f in L²" is thus part of the hypothesis `BoundedRiesz`, not a
   consequence. (The text says this follows from Lemma global-growth, which we
   do not have; we keep it as an assumption of the bound, as the text states the
   bound for "R f defined as an L² function".)
7. Bound (2): "f real scalar in L²(μ)" is `MemLp f 2 μ` with real values.
   "R f is an R^d-valued L²(μ) function" is `MemLp (truncRiesz …) 2 μ`.
   The norm bound uses `eLpNorm` (ℝ≥0∞-valued, so no junk), with
   `ENNReal.ofReal C_R` as the constant. Negative C_R would make the hypothesis
   force all eLpNorms to be 0, so the text's intent "C_R ≥ 0" is implicit; we did
   not add a hypothesis for it.
8. Definition 1.2: θ > 0 and M < ∞ are θ : ℝ with 0 < θ and M : ℝ≥0 (LipschitzOnWith
   takes ℝ≥0). "M-Lipschitz map g : B(0, r) → R^d" is `LipschitzOnWith M g (ball 0 r)`
   with g defined on all of R^n (only its restriction to the ball matters). The
   measure of B(x, r) ∩ g(B(0, r)) uses `g '' ball 0 r`. The text's measurability
   of that set is not assumed; μ is an outer measure in Lean, so the inequality
   is meaningful.
9. Quantifiers: "θ and M depend only on d, n, C_AD, C_R" is read as
   ∀ d n C_AD C_R (with the d, n side conditions), ∃ θ M, ∀ μ, (hypotheses) → URWith.
   Thus θ, M are chosen before μ. Definition 1.2 has ∃ θ M before ∀ x r, and
   `IsURWith` has them explicitly. The text's constants are also chosen before x
   and r, matching `IsURWith`. `IsUniformlyRectifiable` is the ∃ θ M form.
10. Dimension hypotheses: the text's `2 ≤ n ≤ d - 2` with d ≥ 4 is encoded as
   `4 ≤ d`, `2 ≤ n`, `n + 2 ≤ d` to avoid ℕ subtraction. The hypothesis
   `n ≤ d` from the text's standing assumptions is implied.
11. Radius sets: `ball` is the open Euclidean ball (text: balls are open).
-/

