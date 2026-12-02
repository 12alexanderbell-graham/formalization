import Mathlib

/-! Target O, run 2026-12-02T0828Z: readers A, B, C of liphilbert, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0828Z/O/liphilbert/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0828Z/O/liphilbert/B/reading.lean

open MeasureTheory Filter Topology

namespace ReaderB

/-- The plane `ℝ²` (Euclidean norm; `volume` is Lebesgue measure). -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `v` is a unit vector field on the plane (values on the circle `S¹`) that is Lipschitz. -/
def IsLipUnitField (v : Plane → Plane) : Prop :=
  (∀ x, ‖v x‖ = 1) ∧ ∃ K : NNReal, LipschitzWith K v

/-- `L` is the Lipschitz seminorm `Lip(v)`: the least Lipschitz constant (no `sInf` junk: stated as
`IsLeast`). -/
def IsLipConst (v : Plane → Plane) (L : NNReal) : Prop :=
  IsLeast {K : NNReal | LipschitzWith K v} L

/-- The short directional Hilbert transform with truncation `ε` and outer length `a`:
`H^ε_{v,a} f (x) = ∫_{ε<|t|<a} f(x - t v(x)) dt/t`. For Schwartz `f` and `0 < ε` the integrand is
bounded and continuous on a bounded set bounded away from `t = 0`, hence integrable: the Bochner
integral is the genuine integral (no junk value `0` from non-integrability), and `1/t` is never
evaluated at `t = 0`. -/
noncomputable def truncHilbert (v : Plane → Plane) (a ε : ℝ) (f : SchwartzMap Plane ℝ)
    (x : Plane) : ℝ :=
  ∫ t in {t : ℝ | ε < |t| ∧ |t| < a}, f (x - t • v x) * (1 / t)

/-- `g` is the symmetric principal value of the transform at outer length `a`: pointwise, at every
point, `H^ε_{v,a} f x → g x` as `ε ↓ 0`. (Stating it as a predicate avoids `limUnder` junk.) -/
def IsPV (v : Plane → Plane) (a : ℝ) (f : SchwartzMap Plane ℝ) (g : Plane → ℝ) : Prop :=
  ∀ x, Tendsto (fun ε => truncHilbert v a ε f x) (𝓝[>] 0) (𝓝 (g x))

/-- Uniform truncation bound with constants `a`, `C`: for all Lipschitz unit fields with `Lip(v) ≤ 1`,
all Schwartz `f`, all `0 < ε < a`: `‖H^ε_{v,a} f‖_{L²} ≤ C ‖f‖_{L²}`. The L² norm is `eLpNorm … 2`,
valued in `ℝ≥0∞`, so the left side being `⊤` makes the inequality false (no `toReal` junk). -/
def TruncBound (a C : ℝ) : Prop :=
  ∀ v : Plane → Plane, (∀ x, ‖v x‖ = 1) → LipschitzWith 1 v →
    ∀ f : SchwartzMap Plane ℝ, ∀ ε : ℝ, 0 < ε → ε < a →
      eLpNorm (truncHilbert v a ε f) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume

/-- Theorem 1.1 (both displays, with the same constants `a_*`, `C_*`). -/
theorem reading_liphilbert_thm1_1 :
    ∃ a C : ℝ, 0 < a ∧ a < 1 / 2 ∧ 0 ≤ C ∧ TruncBound a C ∧
      ∀ v : Plane → Plane, (∀ x, ‖v x‖ = 1) → LipschitzWith 1 v →
        ∀ f : SchwartzMap Plane ℝ, ∃ g : Plane → ℝ, IsPV v a f g ∧
          eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume ∧
          ∀ lam : ℝ, 0 < lam →
            ENNReal.ofReal lam ^ 2 * volume {x | lam < |g x|}
              ≤ ENNReal.ofReal C ^ 2 * eLpNorm f 2 volume ^ 2 := sorry

/-- Scaled form: if `a, C` satisfy the uniform truncation bound at outer length `a` for fields of
Lipschitz constant at most one, then for every unit field with `Lip(v) = L_v > 0`, the same constant `C`
works at outer length `a / L_v` (for `0 < ε < a / L_v`). -/
theorem reading_liphilbert_scaled (a C : ℝ) (ha : 0 < a) (h : TruncBound a C)
    (v : Plane → Plane) (hv : ∀ x, ‖v x‖ = 1) (L : NNReal) (hL : IsLipConst v L)
    (hpos : 0 < L) :
    ∀ f : SchwartzMap Plane ℝ, ∀ ε : ℝ, 0 < ε → ε < a / (L : ℝ) →
      eLpNorm (truncHilbert v (a / (L : ℝ)) ε f) 2 volume
        ≤ ENNReal.ofReal C * eLpNorm f 2 volume := sorry

/-- The change-of-variables identity of the scaling argument: with `vt X = v(X/L)` and
`f̃ X = f(X/L)` (given as hypotheses, `f̃` Schwartz), `Lip(vt) = 1`,
`H^ε_{v,a/L} f (x) = H^{Lε}_{vt,a} f̃ (L x)` and `‖f̃‖₂ = L ‖f‖₂`. -/
theorem reading_liphilbert_scaling_identity (v vt : Plane → Plane) (hv : ∀ x, ‖v x‖ = 1)
    (L : NNReal) (hL : IsLipConst v L) (hpos : 0 < L)
    (hvt : ∀ X, vt X = v ((L : ℝ)⁻¹ • X)) (f ft : SchwartzMap Plane ℝ)
    (hft : ∀ X, ft X = f ((L : ℝ)⁻¹ • X)) (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    IsLipConst vt 1 ∧
    (∀ x, truncHilbert v (a / (L : ℝ)) ε f x
        = truncHilbert vt a ((L : ℝ) * ε) ft ((L : ℝ) • x)) ∧
    eLpNorm ft 2 volume = ENNReal.ofReal (L : ℝ) * eLpNorm f 2 volume := sorry

/-
AMBIGUITIES AND CHOICES.
* Plane: `EuclideanSpace ℝ (Fin 2)` with its `volume` (the Lebesgue measure; standard orthonormal
  basis, so volume of the unit square is 1). `S¹` is the set of unit vectors, so a "unit vector field"
  is `v : Plane → Plane` with `‖v x‖ = 1` for all `x`; "Lipschitz" is `LipschitzWith K v` for some K.
* `Lip(v) ≤ 1` is `LipschitzWith 1 v`. `Lip(v) = L_v` is `IsLipConst` (least element of the set of
  `NNReal` Lipschitz constants), which is a legitimate statement (no `sInf`/`sSup` junk); it gives
  `L_v = 0` iff `v` constant, excluded by `0 < L`.
* Schwartz functions: `SchwartzMap Plane ℝ` (real-valued; the source does not say real or complex;
  the Hilbert transform is real-linear with real kernel, so the complex case follows with the same
  constant for real and imaginary parts up to a factor; I chose real). 
* `H^ε_{v,a} f(x)` = `∫ t in {t | ε < |t| ∧ |t| < a}, f(x - t v(x)) * (1/t)`, taken for `ε > 0` (so
  `t ≠ 0` on the domain; `1/t` is not evaluated at 0) and arbitrary `a`; for `ε ≥ a` the set is empty
  and the integral is `0` (this regime is never used: theorems require `ε < a`). The integrand is
  continuous, bounded, on a finite-measure set, so no non-integrability junk. The text's `0<ε<a`
  is enforced in each theorem by hypotheses on `ε`.
* Principal value: not `limUnder`; `IsPV` says `Tendsto` to `g x` along `𝓝[>] 0` at every point
  `x`; Theorem 1.1 asserts such a pointwise limit function `g` exists for every Schwartz `f` (the
  text's stated fact) and obeys both bounds. `g` is unique pointwise (Hausdorff).
* L² norm: `eLpNorm · 2 volume : ℝ≥0∞` (genuinely infinite when not in L², so the inequalities
  are never trivially satisfied/falsified by `toReal` junk). `‖f‖_2` for Schwartz `f` is finite.
* Constants: `a_* ∈ (0,1/2)`, `C_* < ∞` real, `0 ≤ C_*` added (the bound is meaningless
  otherwise; any valid `C_*` can be taken nonnegative). "Absolute" = chosen before `v`, `f`: the
  `∃ a C` sits in front of `∀ v`.
* Theorem 1.1's two displays combine into one statement since they share `a_*`, `C_*` (the second
  "therefore" refers to the same constants); the first display is isolated as `TruncBound a C`.
  Weak (2,2): `λ² |{|g| > λ}| ≤ C² ‖f‖₂²` (multiplied form of `|{...}| ≤ C² λ⁻² ‖f‖₂²` for `λ > 0`),
  with measure `volume : ℝ≥0∞` (finite or not), `‖f‖₂²` as `eLpNorm f 2 volume ^ 2`.
* Scaled form: stated for any `a, C` with `TruncBound a C` ("the same constant"), outer length `a/L_v`,
  `ε < a / L_v` (the image of `Lε < a`). The theorem `reading_liphilbert_scaled` is the headline
  claim; `reading_liphilbert_scaling_identity` additionally records the displayed identities
  (`Lip(vt)=1`, the change of variables, `‖f̃‖₂ = L ‖f‖₂`); `vt`, `f̃` are given by their defining equations
  as hypotheses (to avoid constructing a Schwartz function by scaling).
* The case `L_v = 0` (constant field, reduction to the 1D Hilbert transform) is a remark, not a claim
  with a stated constant; not formalized.
* Junk check: no ℕ subtraction; `1/t` only for `t` in a set avoiding 0; `a / L` with `L > 0`;
  no sSup/log/rpow/deriv/limUnder/ncard; integrals integrable as argued above.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0828Z/O/liphilbert/C/reading.lean

/-!
# Reading C of target O102: Hilbert transforms along Lipschitz directions

The plane is the Euclidean space `EuclideanSpace ℝ (Fin 2)`. A Lipschitz unit vector
field is a map `v` of the plane whose values have Euclidean norm one. The short directional
Hilbert transform is an integral over the set of parameters with `ε < |t| < a`, and its
symmetric principal value is a limit as `ε` decreases to zero. Schwartz functions are
complex valued, and the L² norms are the extended norms `eLpNorm`, so no junk value of a
divergent quantity is produced.
-/

open MeasureTheory Filter Topology Set

namespace ReaderC

noncomputable section

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A unit vector field: every value has Euclidean norm one (values in S¹). -/
def IsUnitField (v : Plane → Plane) : Prop :=
  ∀ x, ‖v x‖ = 1

/-- `L` is the Lipschitz constant `Lip(v)`: the least `L' ≥ 0` with
`‖v x − v y‖ ≤ L' ‖x − y‖` for all `x, y`. -/
def IsLipConst (v : Plane → Plane) (L : ℝ) : Prop :=
  IsLeast {L' : ℝ | 0 ≤ L' ∧ ∀ x y, ‖v x - v y‖ ≤ L' * ‖x - y‖} L

/-- The truncated short directional Hilbert transform
`H^ε_{v,a} f(x) = ∫_{ε<|t|<a} f(x − t v(x)) dt/t`. The set `{t | ε < |t| < a}` is written as
`Ioo ε a ∪ Ioo (−a) (−ε)`; the direction is frozen at the output point `x`. This is the
literal Lebesgue integral, and it is only used with `0 < ε < a`, where the integrand is
bounded by a constant times `1/ε` on a bounded set, hence integrable for a Schwartz `f`.
(For `ε` at or above `a` the set is empty and the value is 0, and for `ε ≤ 0` the value is
not meaningful; the statements below only use `0 < ε < a`.) -/
def truncHilbert (v : Plane → Plane) (a ε : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane) : ℂ :=
  ∫ t in (Ioo ε a ∪ Ioo (-a) (-ε)), f (x - t • v x) / (t : ℂ)

/-- The symmetric principal value `lim_{ε↓0} H^ε_{v,a} f (x)` exists at `x`. -/
def PVExists (v : Plane → Plane) (a : ℝ) (f : SchwartzMap Plane ℂ) (x : Plane) : Prop :=
  ∃ L : ℂ, Tendsto (fun ε : ℝ => truncHilbert v a ε f x) (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- The symmetric principal value as a function. It equals the genuine limit wherever
`PVExists` holds (the theorems assert `PVExists` at every point, so no `limUnder` junk
value is ever used). -/
def principalValue (v : Plane → Plane) (a : ℝ) (f : SchwartzMap Plane ℂ) : Plane → ℂ :=
  fun x => limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ => truncHilbert v a ε f x)

/-- Theorem 1.1 of the excerpt, both displays: there are absolute constants `a_*` in
`(0, 1/2)` and `C_* < ∞` such that, for every Lipschitz unit field with `Lip(v) ≤ 1`:
(i) the uniform truncation bound `sup_{0<ε<a_*} ‖H^ε_{v,a_*} f‖_2 ≤ C_* ‖f‖_2` for Schwartz f,
written with the sup replaced by "for every such ε";
(ii) the symmetric principal value exists at every point, and
`‖H_{v,a_*} f‖_2 ≤ C_* ‖f‖_2`;
(iii) the weak-(2,2) bound `|{x : |H_{v,a_*} f(x)| > λ}| ≤ C_*² λ^{-2} ‖f‖_2²` for `λ > 0`. -/
theorem reading_O102_thm1_1 :
    ∃ aStar CStar : ℝ, 0 < aStar ∧ aStar < (1 : ℝ) / 2 ∧ 0 ≤ CStar ∧
      (∀ v : Plane → Plane, IsUnitField v → (∀ x y, ‖v x - v y‖ ≤ ‖x - y‖) →
        ∀ f : SchwartzMap Plane ℂ, ∀ ε : ℝ, 0 < ε → ε < aStar →
          eLpNorm (truncHilbert v aStar ε f) 2 volume ≤
            ENNReal.ofReal CStar * eLpNorm (⇑f) 2 volume) ∧
      (∀ v : Plane → Plane, IsUnitField v → (∀ x y, ‖v x - v y‖ ≤ ‖x - y‖) →
        ∀ f : SchwartzMap Plane ℂ,
          (∀ x, PVExists v aStar f x) ∧
          eLpNorm (principalValue v aStar f) 2 volume ≤
            ENNReal.ofReal CStar * eLpNorm (⇑f) 2 volume ∧
          ∀ lam : ℝ, 0 < lam →
            volume {x : Plane | lam < ‖principalValue v aStar f x‖} ≤
              ENNReal.ofReal (CStar ^ 2 * (lam ^ 2)⁻¹) * (eLpNorm (⇑f) 2 volume) ^ 2) :=
  sorry

/-- The scaled form: with the same absolute constants `a_*`, `C_*` as in Theorem 1.1, for a
unit field with `Lip(v) = L_v > 0`, the truncation bound holds at outer length `a_*/L_v`
with the same constant `C_*`. -/
theorem reading_O102_scaled_truncation :
    ∃ aStar CStar : ℝ, 0 < aStar ∧ aStar < (1 : ℝ) / 2 ∧ 0 ≤ CStar ∧
      (∀ v : Plane → Plane, IsUnitField v → (∀ x y, ‖v x - v y‖ ≤ ‖x - y‖) →
        ∀ f : SchwartzMap Plane ℂ, ∀ ε : ℝ, 0 < ε → ε < aStar →
          eLpNorm (truncHilbert v aStar ε f) 2 volume ≤
            ENNReal.ofReal CStar * eLpNorm (⇑f) 2 volume) ∧
      (∀ v : Plane → Plane, ∀ LV : ℝ, IsUnitField v → IsLipConst v LV → 0 < LV →
        ∀ f : SchwartzMap Plane ℂ, ∀ ε : ℝ, 0 < ε → ε < aStar / LV →
          eLpNorm (truncHilbert v (aStar / LV) ε f) 2 volume ≤
            ENNReal.ofReal CStar * eLpNorm (⇑f) 2 volume) :=
  sorry

end

end ReaderC

/-
Ambiguities and choices (reader C, O102):

1. Plane: `EuclideanSpace ℝ (Fin 2)`, Euclidean norm (not the sup norm of ℝ × ℝ).
   S¹ is the set of vectors of Euclidean norm one (`IsUnitField`).
2. Lipschitz: `Lip(v)` is the least Lipschitz constant (`IsLipConst`), an `IsLeast` over
   the set of nonnegative admissible constants. The hypothesis `Lip(v) ≤ 1` is written as
   `∀ x y, ‖v x − v y‖ ≤ ‖x − y‖`, which is equivalent. No `sInf` is used.
3. Truncation: `truncHilbert v a ε f x` is the Lebesgue integral over
   `Ioo ε a ∪ Ioo (−a) (−ε)` of `f (x − t • v x) / t` (complex division by the real t cast to ℂ).
   The direction v(x) is frozen at the output point. Junk: for `0 < ε < a` the integrand is
   integrable (bounded by a constant times 1/ε on a bounded set, f Schwartz, v continuous, so
   measurable), so the Bochner integral is the true value. Outside `0 < ε < a` the value is not
   used by any statement. An empty set gives the integral 0, which is the correct meaning only
   for ε ≥ a; for ε ≤ 0 the integral is not claimed to be meaningful.
4. Principal value: `PVExists v a f x` is the existence of the limit along ε ↓ 0 (filter
   `𝓝[>] 0`) in ℂ. `principalValue v a f x` is `limUnder`, which is junk when the limit does
   not exist; it is used only inside the conjunctions that first assert `PVExists` at every
   point. The Lean statement of the weak-(2,2) bound uses the set `{x | λ < ‖PV x‖}` for
   λ > 0.
5. L² norms: `eLpNorm g 2 volume : ℝ≥0∞` with `volume` on `Plane` (Lebesgue measure from the
   Euclidean inner-product space). Bounds are written in ℝ≥0∞ with `ENNReal.ofReal C`; the
   right-hand side `ENNReal.ofReal C * eLpNorm f 2 volume` has no ⊤ issue for Schwartz f.
   For `eLpNorm` of a non-measurable function the value is still the defined extended
   quantity (no `∫` junk), and every function here is continuous or measurable.
6. Schwartz functions: `SchwartzMap Plane ℂ` (complex valued), with `⇑f` the underlying
   function.
7. Uniform truncation bound: the excerpt's `sup_{0<ε<a_*}` is an operator bound for each
   inner truncation. It is written as "for every ε with 0 < ε < a_*", which has the same
   meaning (the sup is ≤ C_* exactly when each member is ≤ C_*). No `iSup` is used.
8. Constants: `a_*` and `C_*` are existentially quantified before the universal quantifiers
   over v and f, so they are absolute. `0 < a_* < 1/2` and `0 ≤ C_*` are stated (the excerpt's
   `C_* < ∞` is automatic for a real number).
9. Weak (2,2): the excerpt's `|{x : |H f(x)| > λ}| ≤ C_*² λ^{-2} ‖f‖_2²` is written as
   `volume {x | λ < ‖PV x‖} ≤ ENNReal.ofReal (C_*² (λ²)⁻¹) * (eLpNorm f 2 volume)²`. The
   `(λ²)⁻¹` is inverse of a positive real, with λ > 0 assumed.
10. Scaled form: the brief's scaled claim (same constants at outer length a_*/L_v) is stated
    for the truncation bound only, with `aStar / LV` as the outer length and the constants
    `aStar`, `CStar` as in the unscaled bound (existential, shared with the Lip ≤ 1 clause).
    The principal-value bounds at outer length a_*/L_v are not stated separately.
11. Rotation and Fubini remarks (the constant-field case, L_v = 0) are not stated, since the
    scaled form is only for L_v > 0 as in the brief.
-/
