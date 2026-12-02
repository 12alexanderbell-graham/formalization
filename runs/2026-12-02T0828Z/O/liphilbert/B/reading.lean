import Mathlib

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
