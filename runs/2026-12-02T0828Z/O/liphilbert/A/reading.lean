import Mathlib

/-!
# Blind reading A: O102, Hilbert transforms along Lipschitz directions

A uniform `L²` bound for the short directional Hilbert transform
`H^ε_{v,a} f(x)`, the integral over `ε < |t| < a` of `f(x - t v(x))` against the kernel
`t⁻¹ dt`, along a Lipschitz unit vector field
`v : ℝ² → S¹` with `Lip(v) ≤ 1`, at an absolute outer length `a_*`, uniform in the inner
truncation `ε`; the principal-value `L²` and weak-type bounds; and the rescaled statement
at outer length `a_*` divided by `Lip(v)`.

The plane is `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`; test functions
are complex-valued Schwartz functions (`SchwartzMap`); `L²` norms are `eLpNorm · 2`.
-/

namespace ReaderA

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `v` takes values in the unit circle `S¹ ⊆ ℝ²`. -/
def IsUnitField (v : Plane → Plane) : Prop :=
  ∀ x : Plane, ‖v x‖ = 1

/-- A Lipschitz unit vector field `v : ℝ² → S¹`. -/
def IsLipschitzUnitField (v : Plane → Plane) : Prop :=
  IsUnitField v ∧ ∃ K : ℝ≥0, LipschitzWith K v

/-- `Lip(v) = L`: `L` is the least Lipschitz constant of `v` (Euclidean metric on both
sides), written without `sInf`. -/
def LipConstEq (v : Plane → Plane) (L : ℝ) : Prop :=
  0 ≤ L ∧ LipschitzWith (Real.toNNReal L) v ∧ ∀ K : ℝ≥0, LipschitzWith K v → L ≤ (K : ℝ)

/-- The short directional Hilbert transform
`H^ε_{v,a} f(x) = ∫_{ε<|t|<a} f(x - t v(x)) dt/t` (used for `0 < ε < a`). For bounded
continuous `f` the integrand is integrable on this set of finite measure on which
`|1/t| ≤ 1/ε`, so the Bochner integral is the true integral. -/
def truncHilbert (v : Plane → Plane) (a ε : ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ t in {t : ℝ | ε < |t| ∧ |t| < a}, f (x - t • v x) / (t : ℂ)

/-- First display at outer length `a` with constant `C`: for every Schwartz `f` and
every `0 < ε < a`, `H^ε_{v,a} f ∈ L²` and `‖H^ε_{v,a} f‖₂ ≤ C ‖f‖₂` (the supremum over
`ε` is outside the norm, so it is a bound for each `ε`). -/
def TruncBoundAt (v : Plane → Plane) (a C : ℝ) : Prop :=
  ∀ f : SchwartzMap Plane ℂ, ∀ ε : ℝ, 0 < ε → ε < a →
    MemLp (truncHilbert v a ε (f : Plane → ℂ)) 2 volume ∧
      eLpNorm (truncHilbert v a ε (f : Plane → ℂ)) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (f : Plane → ℂ) 2 volume

/-- Second display at outer length `a` with constant `C`: for every Schwartz `f`, the
symmetric principal value `H_{v,a} f(x) = lim_{ε↓0} H^ε_{v,a} f(x)` exists at every
point (it is the function `g`), `‖H_{v,a} f‖₂ ≤ C ‖f‖₂`, and
`|{x : |H_{v,a} f(x)| > λ}| ≤ C² λ⁻² ‖f‖₂²` for every `λ > 0`. -/
def PVBoundAt (v : Plane → Plane) (a C : ℝ) : Prop :=
  ∀ f : SchwartzMap Plane ℂ, ∃ g : Plane → ℂ,
    (∀ x : Plane,
      Tendsto (fun ε : ℝ => truncHilbert v a ε (f : Plane → ℂ) x) (𝓝[>] 0) (𝓝 (g x))) ∧
    MemLp g 2 volume ∧
    eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm (f : Plane → ℂ) 2 volume ∧
    ∀ lam : ℝ, 0 < lam →
      volume {x : Plane | lam < ‖g x‖} ≤
        ENNReal.ofReal (C ^ 2 * (lam ^ 2)⁻¹) * eLpNorm (f : Plane → ℂ) 2 volume ^ 2

/-- Theorem 1.1, first display: there are absolute constants `a_* ∈ (0, 1/2)` and
`C_* < ∞` such that every Lipschitz field `v : ℝ² → S¹` with `Lip(v) ≤ 1` satisfies
`sup_{0<ε<a_*} ‖H^ε_{v,a_*} f‖₂ ≤ C_* ‖f‖₂` for all Schwartz `f`. -/
theorem reading_liphilbert_thm_1_1_truncated :
    ∃ aStar CStar : ℝ, 0 < aStar ∧ aStar < 1 / 2 ∧ 0 ≤ CStar ∧
      ∀ v : Plane → Plane, IsLipschitzUnitField v → LipschitzWith 1 v →
        TruncBoundAt v aStar CStar := sorry

/-- Theorem 1.1, both displays with the same constants: the truncated bound, and for the
symmetric principal value (which exists) the `L²` bound and the weak-(2,2) bound. -/
theorem reading_liphilbert_thm_1_1_principal_value :
    ∃ aStar CStar : ℝ, 0 < aStar ∧ aStar < 1 / 2 ∧ 0 ≤ CStar ∧
      ∀ v : Plane → Plane, IsLipschitzUnitField v → LipschitzWith 1 v →
        TruncBoundAt v aStar CStar ∧ PVBoundAt v aStar CStar := sorry

/-- Scaled form: with the same constants `a_*, C_*` as in Theorem 1.1, every Lipschitz
unit field with `Lip(v) = L_v > 0` satisfies both displays at outer length `a_*/L_v`
("the theorem thus has the same constant at outer length `a_*/L_v`"). -/
theorem reading_liphilbert_scaled :
    ∃ aStar CStar : ℝ, 0 < aStar ∧ aStar < 1 / 2 ∧ 0 ≤ CStar ∧
      (∀ v : Plane → Plane, IsLipschitzUnitField v → LipschitzWith 1 v →
        TruncBoundAt v aStar CStar ∧ PVBoundAt v aStar CStar) ∧
      ∀ (v : Plane → Plane) (Lv : ℝ), IsUnitField v → LipConstEq v Lv → 0 < Lv →
        TruncBoundAt v (aStar / Lv) CStar ∧ PVBoundAt v (aStar / Lv) CStar := sorry

end

end ReaderA

/-
Ambiguities and choices (reader A).

* Plane and fields. `ℝ²` is `EuclideanSpace ℝ (Fin 2)` (Euclidean norm, Lebesgue measure
  `volume`). `v : ℝ² → S¹` is a function `Plane → Plane` with `‖v x‖ = 1` for all `x`.
  "Lipschitz" and `Lip(v)` use the Euclidean (chordal) distance on `S¹ ⊆ ℝ²`, which is the
  usual reading of `Lip(v)` for a vector field; the arc-length metric on `S¹` would give
  a different constant. `Lip(v) ≤ 1` is `LipschitzWith 1 v` (the least Lipschitz
  constant is attained, so this is equivalent). `Lip(v) = L` is `LipConstEq v L`: `v` is
  `L`-Lipschitz and `L ≤ K` for every Lipschitz constant `K`, avoiding `sInf`.

* `H^ε_{v,a} f(x)`: a Bochner set integral over `{t : ε < |t| < a}` of
  `f (x - t • v x) / t`. Junk values: the set excludes `t = 0`, so the division is
  genuine; for Schwartz (bounded continuous) `f` the integrand is continuous in `t`,
  bounded by `sup |f| / ε` on a set of finite measure, so it is integrable and the
  integral is not the junk `0`. The definition is only used with `0 < ε < a`.

* Schwartz functions: Mathlib's `SchwartzMap Plane ℂ` (complex-valued; the excerpt does
  not say real or complex; complex is the more general reading for an `L²` bound).

* `L²` norm: `eLpNorm g 2 volume` in `ℝ≥0∞`. To avoid `⊤` junk, every bound has the form
  `eLpNorm g 2 ≤ ofReal C * eLpNorm f 2` with `f` Schwartz, so the right side is finite,
  and the conclusions also assert `MemLp g 2` (so `g` is a.e. strongly measurable and the
  lower Lebesgue integral in `eLpNorm` is the true one). `C ≥ 0` is required so that
  `ofReal C` is not a truncation.

* The constants: "absolute constants `a_* ∈ (0, 1/2)`, `C_* < ∞`" is
  `∃ aStar CStar : ℝ, 0 < aStar < 1/2, 0 ≤ CStar` quantified before all fields and all
  `f`. The supremum over `ε` outside the norm is expressed as "for every `0 < ε < a_*`".

* Principal value: "Its symmetric principal value therefore satisfies" is read with the
  same `a_*, C_*`. The principal value is a function `g` with
  `H^ε_{v,a} f(x) → g(x)` as `ε → 0⁺` (`𝓝[>] 0`) at every `x`, so existence is part of
  the statement (no `limUnder`). The weak-(2,2) bound
  `|{x : |H f(x)| > λ}| ≤ C² λ⁻² ‖f‖₂²` is written with `ofReal (C² · (λ²)⁻¹)` for
  `λ > 0` (no division by zero) and the `ℝ≥0∞` square of the finite `eLpNorm f 2`. The
  level set is null-measurable since `g` is a.e. strongly measurable, and `volume` of a
  set is its outer measure in any case.

* Separate theorems: (i) the first display alone; (ii) the full Theorem 1.1, both
  displays with shared constants (the principal value assertions are stated together
  with the truncated bound so that the constants are the theorem's); (iii) the scaled
  form: with the same `a_*, C_*` that satisfy Theorem 1.1, every unit field with
  `Lip(v) = L_v > 0` satisfies both displays at outer length `a_*/L_v` (the inner
  truncation ranging over `0 < ε < a_*/L_v`). The case `L_v = 0` (constant field) is
  discussed in the excerpt only as a remark and is not formalized.

* "Holds for fields depending on both coordinates": no restriction on `v` beyond the
  unit-length and Lipschitz conditions.
-/
