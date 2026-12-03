import Mathlib

open MeasureTheory
open scoped ContDiff ENNReal

namespace ReaderB

/-! ## O133 Sharp one-dimensional Lieb-Thirring constants, reader B -/

/-- `L²(ℝ; ℂ)`. -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- `w` is the weak derivative of `v`: for every smooth compactly supported test function `φ`,
`∫ v φ' = - ∫ w φ`. Both integrands are integrable (`L²` times a bounded function with compact
support), so no Bochner junk value occurs. -/
def WeakDeriv (v w : L2R) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (v : ℝ → ℂ) x * deriv φ x = - ∫ x, (w : ℝ → ℂ) x * φ x

/-- The Sobolev space `H¹(ℝ)` inside `L²(ℝ)`: functions with an `L²` weak derivative. -/
def InH1 (v : L2R) : Prop := ∃ w : L2R, WeakDeriv v w

/-- The potential class: `0 ≤ W ∈ L^{γ+1/2}(ℝ)`, `W` a real function. -/
def Admissible (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ MemLp W (ENNReal.ofReal (γ + 1 / 2)) (volume : Measure ℝ)

/-- `∫ W^{γ+1/2}`. -/
noncomputable def Wnorm (γ : ℝ) (W : ℝ → ℝ) : ℝ := ∫ x, W x ^ (γ + 1 / 2)

/-- `v` is an eigenfunction of `H_{-W}` for the eigenvalue `l`, in the sense of the form:
`v ∈ H¹` with weak derivative `w`, and for every `u ∈ H¹` with weak derivative `z`,
`W conj(v) u` is integrable and
`⟨w, z⟩ - ∫ W conj(v) u = l ⟨v, u⟩`  (`⟨·,·⟩` conjugate linear in the first slot).
This is `h_{-W}(v,u) = l ⟨v,u⟩` for all `u` in the form domain, i.e. `H_{-W} v = l v`. -/
def IsEigen (W : ℝ → ℝ) (l : ℝ) (v : L2R) : Prop :=
  ∃ w : L2R, WeakDeriv v w ∧ ∀ (u z : L2R), WeakDeriv u z →
    Integrable (fun x => (W x : ℂ) * (starRingEnd ℂ) ((v : ℝ → ℂ) x) * (u : ℝ → ℂ) x) ∧
    inner ℂ w z - ∫ x, (W x : ℂ) * (starRingEnd ℂ) ((v : ℝ → ℂ) x) * (u : ℝ → ℂ) x
      = (l : ℂ) * inner ℂ v u

/-- `Tr (H_{-W})_-^γ`, counting multiplicities, as a supremum in `ℝ≥0∞` over finite
orthonormal families of eigenfunctions with negative eigenvalues. -/
noncomputable def Tr (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → L2R) (l : Fin n → ℝ)
    (_ : Orthonormal ℂ v ∧ ∀ i, l i < 0 ∧ IsEigen W (l i) (v i)),
    ∑ i, ENNReal.ofReal ((-(l i)) ^ γ)

/-- The optimal constant `L_{γ,1}`: supremum in `ℝ≥0∞` of the ratio over admissible
`W` with `∫ W^{γ+1/2} > 0` (this is `W ≢ 0`). -/
noncomputable def Lopt (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : Admissible γ W ∧ 0 < Wnorm γ W), Tr γ W / ENNReal.ofReal (Wnorm γ W)

/-- Largest `|λ|^γ` over negative eigenvalues, i.e. the lowest eigenvalue retained alone
(`0` if there is none). -/
noncomputable def Tr1 (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (l : ℝ) (v : L2R) (_ : l < 0 ∧ v ≠ 0 ∧ IsEigen W l v), ENNReal.ofReal ((-l) ^ γ)

/-- The one-bound-state constant `L^{(1)}_{γ,1}`. -/
noncomputable def Lone (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : Admissible γ W ∧ 0 < Wnorm γ W), Tr1 γ W / ENNReal.ofReal (Wnorm γ W)

/-- Semiclassical constant, first printed form. -/
noncomputable def LclInt (γ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ

/-- Semiclassical constant, second printed form. -/
noncomputable def LclGamma (γ : ℝ) : ℝ :=
  Real.Gamma (γ + 1) / (2 * Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2))

/-- The constant on the right of (eq:main) (using the first printed form of `L^cl`). -/
noncomputable def Cmain (γ : ℝ) : ℝ :=
  2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) * LclInt γ

/-- The equality potential `(r+1) sech²(r x)`, `r = (γ - 1/2)⁻¹`, `sech t = 1 / cosh t`. -/
noncomputable def Wopt (γ : ℝ) (x : ℝ) : ℝ :=
  ((γ - 1 / 2)⁻¹ + 1) * (1 / Real.cosh ((γ - 1 / 2)⁻¹ * x)) ^ 2

/-- (eq:main), the inequality. -/
theorem reading_main_inequality (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) (W : ℝ → ℝ)
    (hW : Admissible γ W) : Tr γ W ≤ ENNReal.ofReal (Cmain γ * Wnorm γ W) := sorry

/-- The constant is optimal: `L_{γ,1}` is the right-hand constant. -/
theorem reading_optimal (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    Lopt γ = ENNReal.ofReal (Cmain γ) := sorry

/-- ... and equals `L^{(1)}_{γ,1}`. -/
theorem reading_equals_one_bound_state (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    ENNReal.ofReal (Cmain γ) = Lone γ := sorry

/-- Equality is attained by `Wopt`: it is admissible, nonzero, and
`Tr = C ∫ W^{γ+1/2}` in `ℝ≥0∞`. -/
theorem reading_equality_attained (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    Admissible γ (Wopt γ) ∧ 0 < Wnorm γ (Wopt γ) ∧
      Tr γ (Wopt γ) = ENNReal.ofReal (Cmain γ * Wnorm γ (Wopt γ)) := sorry

/-- The two printed forms of `L^{cl}_{γ,1}` agree (for `γ > 1/2`). -/
theorem reading_Lcl_forms (γ : ℝ) (h : 1 / 2 < γ) : LclInt γ = LclGamma γ := sorry

/-- The abstract: the optimal constant is the one-bound-state constant, and the estimate with all
negative eigenvalues holds for every admissible potential. -/
theorem reading_abstract (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    Lopt γ = Lone γ ∧
      ∀ W : ℝ → ℝ, Admissible γ W → Tr γ W ≤ Lone γ * ENNReal.ofReal (Wnorm γ W) := sorry

/-!
Ambiguities and choices.

* `H¹(ℝ)`: not in Mathlib. I use `L²(ℝ;ℂ)` as `Lp ℂ 2 volume` (a.e. classes) and say `v ∈ H¹` iff
  it has an `L²` weak derivative `w` (`WeakDeriv`, tested against `C^∞` compactly supported
  `φ`). `deriv φ` is applied only to smooth `φ`, so it is never junk. Integrands `v φ'`, `w φ`
  are integrable, so the Bochner integrals are honest. Functions are complex valued, as `|v|²`
  suggests. `H¹` itself is never made a subspace in Lean; it enters only through the
  `∀ u z, WeakDeriv u z` quantifier and `InH1` (not otherwise used).
* The operator `H_{-W}` and the spectral theorem are avoided. An eigenfunction is a form
  eigenfunction (`IsEigen`): `h(v,u) = l ⟨v,u⟩` for all `u` in the form domain. This is the
  same as `v ∈ Dom H_{-W}`, `H_{-W} v = l v`.
* Is `∫ W |v|²` finite? For `W ∈ L^p`, `p = γ + 1/2 > 1`, and `v ∈ H¹ ⊂ L² ∩ L^∞`, `|v|²` is in
  `L¹ ∩ L^∞`, so by Hölder `W|v|²` is integrable. I do not rely on that: `IsEigen` carries
  integrability of `W conj(v) u` as an explicit conjunct, so no non-integrable Bochner junk
  can satisfy it (for large `γ` the predicate is the stricter reading, but the theorems have
  `γ < 3/2`, where it is automatic).
* Multiplicity and infinite sums: `Tr` is the supremum in `ℝ≥0∞` over `n`, orthonormal
  families `v : Fin n → L²` of eigenfunctions with eigenvalues `l i < 0`, of
  `∑ ofReal(|l i|^γ)`. Because the form operator is self-adjoint, this equals the sum over
  negative eigenvalues with multiplicity (finite or `⊤`). Terms are nonnegative, so the supremum
  is the sum. `n = 0` gives `0`, so the `iSup` is never over an empty family. `(-l)^γ` has a
  positive base, so `rpow` is honest. A reader of the excerpt gets that "negative spectrum
  discrete" is not used in the definition, only in the claim that this equals the printed sum.
* `0 ≤ W ∈ L^{γ+1/2}`: `W : ℝ → ℝ` with `W x ≥ 0` for every `x` (pointwise, not a.e.; every class
  has such a representative) and `MemLp W (ofReal (γ + 1/2)) volume`. `∫ W^{γ+1/2}` is the
  Bochner integral of `W x ^ (γ+1/2)` (`rpow` of a nonnegative base), integrable by `MemLp`.
* `W ≢ 0` is encoded as `0 < ∫ W^{γ+1/2}`, which is equivalent for admissible `W` and makes
  the denominator in `(0,∞)`, so `ℝ≥0∞` division is not junk. For non-admissible `W` the
  supremum does not range.
* `L_{γ,1}`: `iSup` in `ℝ≥0∞` (complete lattice, so no unbounded-`sSup` junk, and `⊤` is an
  honest value allowed by the excerpt before the theorem). Index set is nonempty in fact, and
  an empty one would give `0`.
* `L^{(1)}_{γ,1}`: the excerpt gives only a phrase. I read it as the supremum over `W` of
  `|λ_1(W)|^γ / ∫ W^{γ+1/2}` with `λ_1` the lowest eigenvalue; `Tr1` is the supremum of
  `|l|^γ` over negative form eigenvalues (the lowest gives the largest). Alternative readings
  (restricting `W` to one-bound-state potentials) are not formalized.
* Semiclassical constant: `LclInt` with `(1-ξ²)_+ = max (1-ξ²) 0` and `rpow` with a nonnegative
  base, `γ > 1/2 > 0`; `LclGamma` the Gamma form (Gamma at positive arguments). Both forms are in
  the statement as separate defs; equality is a separate theorem for `γ > 1/2`.
* (eq:main) is stated in `ℝ≥0∞`: `Tr ≤ ofReal (C * ∫ W^p)`, with `C = 2 ((γ-1/2)/(γ+1/2))^(γ-1/2) L^cl`,
  base positive since `γ > 1/2`.
* Equality potential: `sech t = 1 / cosh t` (`cosh ≥ 1`, no division by zero), `r = (γ - 1/2)⁻¹`.
  "Attained" means: `Wopt` is admissible, `∫ Wopt^p > 0`, and `Tr γ Wopt` equals the right-hand
  side exactly in `ℝ≥0∞` (in particular finite).
* The abstract's sentence is split: `Lopt = Lone` and the inequality with `Lone` (a bound
  by the one-bound-state constant, all eigenvalues included via `Tr`) for all admissible `W`.
* The range `1/2 < γ < 3/2` is a hypothesis of each theorem; `γ ≥ 3/2` is not treated.
* Signed potentials (the excerpt's Corollary) are not formalized.
-/

end ReaderB
