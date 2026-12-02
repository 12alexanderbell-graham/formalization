import Mathlib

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
