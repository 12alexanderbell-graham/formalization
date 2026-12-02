import Mathlib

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
