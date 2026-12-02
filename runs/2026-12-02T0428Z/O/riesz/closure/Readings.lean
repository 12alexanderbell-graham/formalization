import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of riesz, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/riesz/A/reading.lean

/-!
# Blind reading A of O82: Riesz transforms and uniform rectifiability in higher codimension

Ahlfors–David regularity with admissible radii, the hard truncations of the
`n`-dimensional Riesz transform and their uniform `L²` bound, uniform rectifiability,
and the main theorem (with the uniformity of the constants in its last sentence).
-/

open MeasureTheory Metric

namespace ReaderA

/-- The ambient space `ℝ^d` (Euclidean norm, so balls are Euclidean balls). -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- A Radon measure: a Borel measure (the measurable structure on `Rd d` is the Borel one)
that is finite on compact sets and regular. -/
def IsRadon (μ : Measure (Rd d)) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ μ.Regular

/-- `E = supp μ` (Mathlib's `Measure.support`: points all of whose neighbourhoods have
positive measure). -/
def suppE (μ : Measure (Rd d)) : Set (Rd d) := μ.support

/-- `D_E = diam E`, valued in `[0, ∞]` so that `D_E = ∞` is allowed; `Metric.ediam ∅ = 0`
matches the convention `D_E = 0` for empty `E`. -/
noncomputable def diamE (μ : Measure (Rd d)) : ENNReal := Metric.ediam (suppE μ)

/-- Admissible radii: `0 < r ≤ D_E`. -/
def IsAdmissible (μ : Measure (Rd d)) (r : ℝ) : Prop :=
  0 < r ∧ ENNReal.ofReal r ≤ diamE μ

/-- Definition 1.1: `μ` is an `n`-Ahlfors–David regular Radon measure with constant
`C_AD ≥ 1`. -/
def IsADRegular (n : ℕ) (μ : Measure (Rd d)) (C_AD : ℝ) : Prop :=
  IsRadon μ ∧ 1 ≤ C_AD ∧
    ∀ x ∈ suppE μ, ∀ r : ℝ, IsAdmissible μ r →
      ENNReal.ofReal (C_AD⁻¹ * r ^ n) ≤ μ (ball x r) ∧
        μ (ball x r) ≤ ENNReal.ofReal (C_AD * r ^ n)

/-- The Riesz kernel `K_n(z) = z / |z|^{n+1}` (only ever evaluated at `z ≠ 0`). -/
noncomputable def rieszKernel (n : ℕ) (z : Rd d) : Rd d := (‖z‖ ^ (n + 1))⁻¹ • z

/-- The region of integration `{y : |x - y| > ε}`. -/
def farRegion (x : Rd d) (ε : ℝ) : Set (Rd d) := {y | ε < ‖x - y‖}

/-- The hard truncation (1): `R_{μ,ε} f(x) = ∫_{|x-y|>ε} K_n(x-y) f(y) dμ(y)`. -/
noncomputable def hardTruncation (n : ℕ) (μ : Measure (Rd d)) (ε : ℝ) (f : Rd d → ℝ)
    (x : Rd d) : Rd d :=
  ∫ y in farRegion x ε, f y • rieszKernel n (x - y) ∂μ

/-- The transform is bounded on `L²(μ)` with bound `C_R`: for every real `f ∈ L²(μ)` and every
`ε > 0`, the integral (1) exists (for `μ`-a.e. `x`), defines an `ℝ^d`-valued `L²(μ)` function,
and (2) `‖R_{μ,ε} f‖_{L²(μ;ℝ^d)} ≤ C_R ‖f‖_{L²(μ)}` holds. -/
def RieszBounded (n : ℕ) (μ : Measure (Rd d)) (C_R : ℝ) : Prop :=
  ∀ f : Rd d → ℝ, MemLp f 2 μ → ∀ ε : ℝ, 0 < ε →
    (∀ᵐ x ∂μ, IntegrableOn (fun y => f y • rieszKernel n (x - y)) (farRegion x ε) μ) ∧
      MemLp (hardTruncation n μ ε f) 2 μ ∧
      eLpNorm (hardTruncation n μ ε f) 2 μ ≤ ENNReal.ofReal C_R * eLpNorm f 2 μ

/-- The quantitative content of Definition 1.2 with given constants `θ` and `M`: for every
`x ∈ E` and admissible `r` there is an `M`-Lipschitz `g : B_{ℝ^n}(0,r) → ℝ^d` with
`μ(B(x,r) ∩ g(B_{ℝ^n}(0,r))) ≥ θ r^n`. -/
def URWithConstants (n : ℕ) (μ : Measure (Rd d)) (θ : ℝ) (M : NNReal) : Prop :=
  ∀ x ∈ suppE μ, ∀ r : ℝ, IsAdmissible μ r →
    ∃ g : ball (0 : Rd n) r → Rd d, LipschitzWith M g ∧
      ENNReal.ofReal (θ * r ^ n) ≤ μ (ball x r ∩ Set.range g)

/-- Definition 1.2: an `n`-AD regular measure is uniformly `n`-rectifiable if there are
`θ > 0` and `M < ∞`, chosen before `x` and `r`, as in `URWithConstants`. -/
def IsUniformlyRectifiable (n : ℕ) (μ : Measure (Rd d)) : Prop :=
  (∃ C_AD : ℝ, IsADRegular n μ C_AD) ∧
    ∃ θ : ℝ, 0 < θ ∧ ∃ M : NNReal, URWithConstants n μ θ M

/-- Theorem 1.3, first two sentences. -/
theorem reading_main (d n : ℕ) (hd : 4 ≤ d) (hn : 2 ≤ n) (hnd : n + 2 ≤ d)
    (μ : Measure (Rd d)) (C_AD C_R : ℝ)
    (hAD : IsADRegular n μ C_AD) (hR : RieszBounded n μ C_R) :
    IsUniformlyRectifiable n μ := sorry

/-- Theorem 1.3, last sentence: `θ` and `M` are chosen after `d, n, C_AD, C_R` and before `μ`. -/
theorem reading_main_uniform (d n : ℕ) (hd : 4 ≤ d) (hn : 2 ≤ n) (hnd : n + 2 ≤ d)
    (C_AD C_R : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ M : NNReal,
      ∀ μ : Measure (Rd d), IsADRegular n μ C_AD → RieszBounded n μ C_R →
        URWithConstants n μ θ M := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Ambient space: `EuclideanSpace ℝ (Fin d)` so balls `B(x,r)` and `|x - y|` are Euclidean,
   with its Borel measurable structure. `B_{ℝ^n}(0,r)` is the open Euclidean ball in
   `EuclideanSpace ℝ (Fin n)`.
2. Radon measure: "Borel, finite on compact sets and regular" is read as Mathlib's
   `IsFiniteMeasureOnCompacts μ ∧ μ.Regular` (outer regular on all sets, inner regular on
   open sets by compacts). Radon-ness is bundled into `IsADRegular` since the theorem and
   Definition 1.2 only speak of AD regular Radon measures.
3. Support `E = supp μ`: Mathlib's `Measure.support` (the closed support).
4. `D_E = diam E` allowing `∞`: `Metric.ediam` (a supremum in the complete lattice `ENNReal`), valued in `ENNReal`. This avoids the junk
   value `Metric.diam = 0` of an unbounded set. Empty `E` gives `0`, as in the text, and then
   there are no admissible radii (the inequalities have no instances). Admissible means
   `0 < r` and `ofReal r ≤ D_E`.
5. Measures are `ENNReal`-valued; the AD bounds are compared with `ENNReal.ofReal` of the
   positive reals `C_AD⁻¹ r^n` and `C_AD r^n` (no truncation happens since both are positive).
   `C_AD ≥ 1` is part of the definition, as in the text; `C_AD⁻¹` is never `x/0`.
6. Kernel: `K_n(z) = (|z|^{n+1})⁻¹ • z`. At `z = 0` this is `0` (junk), but the truncated
   integral only ranges over `|x - y| > ε > 0`, so `z = x - y ≠ 0` there.
7. Bochner integral junk: the Bochner integral is `0` for non-integrable integrands. The
   boundedness hypothesis therefore explicitly requires integrability of
   `y ↦ f(y) K_n(x-y)` on `{|x-y| > ε}` (i.e. absolute convergence). Ambiguity: "the integral
   defines an `ℝ^d`-valued `L²(μ)` function" — I require this for `μ`-a.e. `x` (an `L²`
   function is an a.e. class), which is the weaker hypothesis; the text remarks that for
   nontrivial AD regular support it holds for every `x` anyway. It also requires
   `MemLp (R_{μ,ε} f) 2 μ` (so `eLpNorm` is the genuine finite `L²` norm) and the bound (2).
8. `f` is a representative of a real `L²(μ)` class (`MemLp f 2 μ`, which includes a.e. strong
   measurability); the truncation does not depend on the representative.
9. `C_R` is a real number; it enters via `ENNReal.ofReal C_R` (a negative `C_R` would just give
   the bound with `0`, a stronger hypothesis). No sign condition was stated in the text.
10. Uniform rectifiability: `M < ∞` is modelled by `M : NNReal` (Lipschitz constant).
    `g` is a function on the subtype `B_{ℝ^n}(0,r)`, literally "g : B(0,r) → ℝ^d", and its
    image is `Set.range g`. The measure of `B(x,r) ∩ g(B)` is `μ` applied to the set (outer
    measure if needed; the set is in fact σ-compact hence Borel). The definition presupposes
    AD regularity, so `IsUniformlyRectifiable` includes `∃ C_AD, IsADRegular n μ C_AD`.
    "The constants are chosen before x and r": `∃ θ M` precede `∀ x r`.
11. Theorem 1.3 hypotheses: `d ≥ 4`, `2 ≤ n ≤ d - 2` written as `n + 2 ≤ d` to avoid ℕ
    subtraction. The standing assumption `1 ≤ n ≤ d` follows.
12. Last sentence ("θ and M can be chosen in terms of d, n, C_AD, C_R alone"): stated
    separately as `reading_main_uniform` with quantifier order
    `∀ d n (constraints) C_AD C_R, ∃ θ > 0, ∃ M, ∀ μ, AD(μ, C_AD) → (2) with C_R → UR(μ, θ, M)`.
    If `C_AD < 1` the hypothesis is never satisfied and the claim is vacuous there.
-/

-- ===== reader B: runs/2026-12-02T0428Z/O/riesz/B/reading.lean

namespace ReaderB

open MeasureTheory Metric Set

/-- Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `E = supp μ`. -/
def suppE {d : ℕ} (μ : Measure (Rd d)) : Set (Rd d) := μ.support

/-- `D_E = diam E` as an extended nonnegative real (so `∞` is allowed, and the empty set has `0`). -/
noncomputable def DE {d : ℕ} (μ : Measure (Rd d)) : ENNReal := Metric.ediam (suppE μ)

/-- Admissible radii: `0 < r ≤ D_E` (every `r > 0` when `D_E = ∞`; none when `D_E = 0`). -/
def Admissible {d : ℕ} (μ : Measure (Rd d)) (r : ℝ) : Prop :=
  0 < r ∧ ENNReal.ofReal r ≤ DE μ

/-- Radon: finite on compact sets and regular. -/
def IsRadon {d : ℕ} (μ : Measure (Rd d)) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ μ.Regular

/-- `n`-Ahlfors–David regularity with constant `C ≥ 1`. -/
def IsADRegular (d n : ℕ) (C : ℝ) (μ : Measure (Rd d)) : Prop :=
  IsRadon μ ∧ 1 ≤ C ∧
    ∀ x ∈ suppE μ, ∀ r : ℝ, Admissible μ r →
      ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μ (ball x r) ∧ μ (ball x r) ≤ ENNReal.ofReal (C * r ^ n)

/-- The kernel `K_n(z) = z / |z|^(n+1)` (used only for `z ≠ 0`). -/
noncomputable def K {d : ℕ} (n : ℕ) (z : Rd d) : Rd d := (‖z‖ ^ (n + 1))⁻¹ • z

/-- Hard truncation `R_{μ,ε} f (x) = ∫_{|x-y|>ε} K_n(x-y) f(y) dμ(y)`. -/
noncomputable def R {d : ℕ} (n : ℕ) (μ : Measure (Rd d)) (ε : ℝ) (f : Rd d → ℝ) (x : Rd d) : Rd d :=
  ∫ y in {y | ε < ‖x - y‖}, f y • K n (x - y) ∂μ

/-- The hard-truncation bound with constant `C_R`: for all real `f ∈ L²(μ)` and `ε > 0`,
the integrals converge absolutely at every `x`, define an `L²` function, and (2) holds. -/
def RieszBounded (d n : ℕ) (CR : NNReal) (μ : Measure (Rd d)) : Prop :=
  ∀ f : Rd d → ℝ, MemLp f 2 μ → ∀ ε : ℝ, 0 < ε →
    (∀ x, IntegrableOn (fun y => f y • K n (x - y)) {y | ε < ‖x - y‖} μ) ∧
    MemLp (R n μ ε f) 2 μ ∧
    eLpNorm (R n μ ε f) 2 μ ≤ (CR : ENNReal) * eLpNorm f 2 μ

/-- Uniform `n`-rectifiability with fixed constants `θ`, `M` (Definition 1.2, conclusion part). -/
def URWith (d n : ℕ) (θ : ℝ) (M : NNReal) (μ : Measure (Rd d)) : Prop :=
  ∀ x ∈ suppE μ, ∀ r : ℝ, Admissible μ r →
    ∃ g : EuclideanSpace ℝ (Fin n) → Rd d,
      LipschitzOnWith M g (ball (0 : EuclideanSpace ℝ (Fin n)) r) ∧
      ENNReal.ofReal (θ * r ^ n) ≤ μ (ball x r ∩ g '' ball (0 : EuclideanSpace ℝ (Fin n)) r)

/-- Definition 1.2: an `n`-AD regular `μ` is uniformly `n`-rectifiable if some `θ > 0`, `M < ∞`
work for all `x`, `r`. -/
def IsUniformlyRectifiable (d n : ℕ) (μ : Measure (Rd d)) : Prop :=
  (∃ C : ℝ, IsADRegular d n C μ) ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ M : NNReal, URWith d n θ M μ

/-- Theorem 1.3, first sentences. Here `n ≤ d - 2` is written `n + 2 ≤ d`. -/
theorem readingMain (d n : ℕ) (hd : 4 ≤ d) (hn2 : 2 ≤ n) (hnd : n + 2 ≤ d)
    (μ : Measure (Rd d)) (C_AD : ℝ) (C_R : NNReal)
    (hAD : IsADRegular d n C_AD μ) (hR : RieszBounded d n C_R μ) :
    IsUniformlyRectifiable d n μ := sorry

/-- Theorem 1.3, last sentence: `θ`, `M` are chosen after `d, n, C_AD, C_R` and before `μ`. -/
theorem readingMainQuantitative (d n : ℕ) (hd : 4 ≤ d) (hn2 : 2 ≤ n) (hnd : n + 2 ≤ d)
    (C_AD : ℝ) (hC : 1 ≤ C_AD) (C_R : NNReal) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ M : NNReal, ∀ μ : Measure (Rd d),
      IsADRegular d n C_AD μ → RieszBounded d n C_R μ → URWith d n θ M μ := sorry

/-!
Ambiguities and choices.

* `E = supp μ` is Mathlib's `Measure.support`. `D_E` is `Metric.ediam E` in `ℝ≥0∞`, so `D_E = ∞` is
  represented honestly (no `Metric.diam` junk 0 for unbounded sets); empty `E` has diam 0. A radius
  is admissible iff `0 < r` and `ofReal r ≤ D_E`; so no admissible radii when `D_E = 0`, all `r>0`
  when `D_E = ∞`.
* Measure values are `ℝ≥0∞`; the AD bounds are `ofReal (C⁻¹ r^n) ≤ μ(B) ≤ ofReal (C r^n)`. `r^n` is a
  natural power of a positive real; `C ≥ 1` is required so `C⁻¹` is not a junk inverse.
* Radon is taken as `IsFiniteMeasureOnCompacts` plus `Measure.Regular` (Borel is automatic for
  Mathlib measures on `EuclideanSpace`, whose measurable space is the Borel one). Radon and
  `1 ≤ C_AD` are part of `IsADRegular`, as in Definition 1.1.
* Balls are open (`Metric.ball`). The kernel `K` uses `‖z‖^(n+1)` with a natural exponent and is only
  evaluated where `‖x - y‖ > ε > 0`, so no division by zero is used.
* The Riesz bound: `f : ℝ^d → ℝ` with `MemLp f 2 μ` (a representative; the integral does not depend on the
  choice up to a.e.). The text says integrals converge absolutely for every `x`; this is stated as
  `IntegrableOn` at every `x` (it is a conclusion of the bound as the text phrases it, so it is part of
  the hypothesis `RieszBounded`), so `∫` is never a junk 0 from non-integrability. `R` is a Bochner
  integral over the restricted measure, value in `ℝ^d`. The L² norm bound is in `eLpNorm` with `C_R`
  an `NNReal`, which is finite since `MemLp` is also asserted; no `⊤` arises on either side.
* Definition 1.2: `g` is only constrained on the open ball (`LipschitzOnWith`), values outside are
  irrelevant (the text's `g` has domain `B(0,r)`); `M : NNReal` encodes `M < ∞`. `IsUniformlyRectifiable`
  includes AD regularity (with some constant), as the definition applies to AD regular measures;
  `URWith` is the constants-fixed conclusion, convenient for the quantitative statement.
* `μ(B ∩ g(B_ℝⁿ(0,r)))`: Mathlib `μ` is an outer measure on all sets, but the image is σ-compact hence
  Borel, so no non-measurability issue arises.
* Quantifiers in the last sentence: `readingMainQuantitative` quantifies `d n C_AD C_R` first, then
  `∃ θ M`, then `∀ μ`. `readingMain` gives the qualitative statement with constants after `μ`
  (which is implied by the quantitative one). `d ≥ 4`, `2 ≤ n ≤ d-2` is written with `n+2 ≤ d` to avoid
  ℕ subtraction. `n ≤ d` in the standing assumptions follows.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0428Z/O/riesz/C/reading.lean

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

