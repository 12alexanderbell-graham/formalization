import Mathlib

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
