import Mathlib

/-!
# Blind reading A of O133 (sharp one-dimensional Lieb–Thirring constants)

Definitions are written from the abstract and introduction excerpt only. The operator
`H_{-W}` is never built: its negative eigenpairs are described through its quadratic form
on a hand-made `H¹(ℝ)`, and the moment `Tr (H_{-W})_-^γ` is an extended nonnegative supremum
over finite orthonormal families of such eigenfunctions.
-/

open MeasureTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace ReaderA
namespace LiebThirring

/-! ### The Sobolev space `H¹(ℝ)` via weak derivatives -/

/-- Real test functions: smooth with compact support. -/
def IsTestFunction (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `w` is a weak derivative of `v`: `∫ v φ' = - ∫ w φ` for every test function `φ`.
(`deriv φ` is the classical derivative of a smooth `φ`, so no junk.) -/
def IsWeakDeriv (v w : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℝ, IsTestFunction φ →
    ∫ x, v x * ((deriv φ x : ℝ) : ℂ) = -∫ x, w x * (φ x : ℂ)

/-- `v ∈ H¹(ℝ)` with weak derivative `w`: `v ∈ L²`, `w ∈ L²`, `w` a weak derivative of `v`. -/
def IsH1Pair (v w : ℝ → ℂ) : Prop :=
  MemLp v 2 ∧ MemLp w 2 ∧ IsWeakDeriv v w

/-- `L²(ℝ)` inner product `⟨v, φ⟩ = ∫ v · conj φ` (linear in the first slot). -/
noncomputable def l2inner (v φ : ℝ → ℂ) : ℂ :=
  ∫ x, v x * conj (φ x)

/-- The sesquilinear form of `h_{-W}`, evaluated on `(v, v')` and `(φ, φ')` where `v'`, `φ'`
are weak derivatives: `∫ v' conj φ' - ∫ W v conj φ`. On the diagonal it is
`∫ |v'|² - ∫ W |v|²`. -/
noncomputable def formSesq (W : ℝ → ℝ) (v v' φ φ' : ℝ → ℂ) : ℂ :=
  (∫ x, v' x * conj (φ' x)) - ∫ x, (W x : ℂ) * v x * conj (φ x)

/-- `E` is a negative eigenvalue of `H_{-W}` with eigenfunction `v`, in the form sense:
`E < 0`, `v ∈ H¹` with some weak derivative `v'`, and `h_{-W}(v, φ) = E ⟨v, φ⟩` for every
`φ ∈ H¹`. (For the operator associated with a closed form this is exactly
`v ∈ dom H_{-W}` and `H_{-W} v = E v`.) Nonvanishing of `v` is imposed by normalization where
used. -/
def IsNegEigenpair (W : ℝ → ℝ) (v : ℝ → ℂ) (E : ℝ) : Prop :=
  E < 0 ∧ ∃ v' : ℝ → ℂ, IsH1Pair v v' ∧
    ∀ φ φ' : ℝ → ℂ, IsH1Pair φ φ' → formSesq W v v' φ φ' = (E : ℂ) * l2inner v φ

/-- A finite `L²`-orthonormal family. -/
def IsOrthonormalFamily {n : ℕ} (v : Fin n → ℝ → ℂ) : Prop :=
  ∀ i j, l2inner (v i) (v j) = if i = j then 1 else 0

/-- `Tr (H_{-W})_-^γ = Σ_{λ_j < 0} |λ_j|^γ` with multiplicity, in `ℝ≥0∞` (it may be `∞`):
the supremum over finite orthonormal families of negative-energy eigenfunctions of
`Σ |E_i|^γ`. Distinct eigenvalues of a self-adjoint operator have orthogonal eigenvectors and
an orthonormal family inside one eigenspace has at most its dimension many members, so this
supremum is the sum over eigenvalues counted with multiplicity. Empty families give `0`. -/
noncomputable def negMoment (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → ℝ → ℂ) (E : Fin n → ℝ)
    (_ : IsOrthonormalFamily v ∧ ∀ i, IsNegEigenpair W (v i) (E i)),
    ∑ i, ENNReal.ofReal (|E i| ^ γ)

/-- The lowest eigenvalue only: `|λ_1(H_{-W})|^γ` if `λ_1 < 0`, else `0`, written as the
supremum of `|E|^γ` over normalized negative eigenpairs (the lowest eigenvalue has the largest
modulus). -/
noncomputable def lowestMoment (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (v : ℝ → ℂ) (E : ℝ) (_ : l2inner v v = 1 ∧ IsNegEigenpair W v E),
    ENNReal.ofReal (|E| ^ γ)

/-! ### Potentials and constants -/

/-- The class `0 ≤ W ∈ L^{γ + 1/2}(ℝ)` (pointwise nonnegative representative). -/
def IsAdmissible (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ MemLp W (ENNReal.ofReal (γ + 1 / 2))

/-- `∫ W^{γ + 1/2}` as a lower Lebesgue integral (finite and, for `W ≢ 0`, positive on the
admissible class). The base `W x` is nonnegative on that class. -/
noncomputable def potIntegral (γ : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (W x ^ (γ + 1 / 2))

/-- Semiclassical constant, first printed form: `(2π)⁻¹ ∫ (1 - ξ²)_+^γ dξ`. -/
noncomputable def LclIntegral (γ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ

/-- Semiclassical constant, second printed form: `Γ(γ+1) / (2 √π Γ(γ + 3/2))`. -/
noncomputable def LclGamma (γ : ℝ) : ℝ :=
  Real.Gamma (γ + 1) / (2 * Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2))

/-- The constant on the right of `(eq:main)`:
`2 ((γ - 1/2)/(γ + 1/2))^{γ - 1/2} L^{cl}_{γ,1}` (base positive for `γ > 1/2`). -/
noncomputable def mainConst (γ : ℝ) : ℝ :=
  2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) * LclIntegral γ

/-- The optimal constant `L_{γ,1}`: supremum over admissible `W ≢ 0` of
`Tr (H_{-W})_-^γ / ∫ W^{γ+1/2}`, in `ℝ≥0∞` (the denominator is in `(0, ∞)` there). -/
noncomputable def optConst (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : IsAdmissible γ W) (_ : ¬ (W =ᵐ[volume] 0)),
    negMoment γ W / potIntegral γ W

/-- The one-bound-state constant `L^{(1)}_{γ,1}`: the same supremum with only the lowest
eigenvalue retained. -/
noncomputable def oneBoundConst (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (_ : IsAdmissible γ W) (_ : ¬ (W =ᵐ[volume] 0)),
    lowestMoment γ W / potIntegral γ W

/-- The equality potential `W(x) = (r+1) sech²(r x)` with `r = (γ - 1/2)⁻¹`;
`sech t = 1 / cosh t` and `cosh > 0`. -/
noncomputable def eqPotential (γ : ℝ) (x : ℝ) : ℝ :=
  let r := (γ - 1 / 2)⁻¹
  (r + 1) * (1 / Real.cosh (r * x)) ^ 2

/-! ### The claims -/

/-- `(eq:main)`: for `1/2 < γ < 3/2` and every admissible `W`. -/
theorem reading_main_inequality (γ : ℝ) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2)
    (W : ℝ → ℝ) (hW : IsAdmissible γ W) :
    negMoment γ W ≤ ENNReal.ofReal (mainConst γ) * potIntegral γ W := sorry

/-- "The constant is optimal": `L_{γ,1}` equals the constant of `(eq:main)`. -/
theorem reading_constant_optimal (γ : ℝ) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    optConst γ = ENNReal.ofReal (mainConst γ) := sorry

/-- "... and equals `L^{(1)}_{γ,1}`". -/
theorem reading_constant_eq_oneBound (γ : ℝ) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    oneBoundConst γ = ENNReal.ofReal (mainConst γ) := sorry

/-- Equality in `(eq:main)` is attained by `W(x) = (r+1) sech²(r x)`: this `W` is admissible,
not a.e. zero, and both sides of `(eq:main)` agree (as elements of `ℝ≥0∞`; the right side is
finite, so the left side is a finite sum attaining it). -/
theorem reading_equality_attained (γ : ℝ) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    IsAdmissible γ (eqPotential γ) ∧ ¬ (eqPotential γ =ᵐ[volume] 0) ∧
      negMoment γ (eqPotential γ) =
        ENNReal.ofReal (mainConst γ) * potIntegral γ (eqPotential γ) := sorry

/-- The two printed forms of `L^{cl}_{γ,1}` agree (stated for `γ > 0`, where
`(1 - ξ²)_+^γ` has no `0^0` issue). -/
theorem reading_Lcl_forms (γ : ℝ) (hγ : 0 < γ) : LclIntegral γ = LclGamma γ := sorry

/-- The abstract: for `1/2 < γ < 3/2` the optimal constant is the one-bound-state constant,
and the estimate with that constant holds for every nonnegative `W ∈ L^{γ+1/2}` with all
negative eigenvalues included. -/
theorem reading_abstract (γ : ℝ) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    optConst γ = oneBoundConst γ ∧
      ∀ W : ℝ → ℝ, IsAdmissible γ W → negMoment γ W ≤ oneBoundConst γ * potIntegral γ W :=
  sorry

end LiebThirring
end ReaderA

/-
Ambiguities and choices (reader A).

1. H¹(ℝ). Mathlib has no Sobolev spaces. I use pairs `(v, v')` of functions `ℝ → ℂ` with
   `v, v' ∈ L²` (`MemLp _ 2`) and `∫ v φ' = -∫ v' φ` for all real smooth compactly supported
   `φ`. The weak derivative is unique only a.e.; instead of choosing one
   (`Classical.choose`) every statement quantifies over the pair. Functions are complex
   valued, as in the excerpt's `|v'|²`, `|v|²`. All Bochner integrals used are of integrable
   functions under the hypotheses: `v φ'` and `v' φ` (L² times bounded compact support),
   `v' conj φ'` and `v conj φ` (L² times L²).

2. Is the form well defined, i.e. is `∫ W |v|²` finite? Yes for my class: `v ∈ H¹(ℝ)` is
   bounded and in L², so `|v|²` (and `v conj φ`) lies in every `L^q` with `1 ≤ q ≤ ∞`, in
   particular in the dual exponent of `γ + 1/2 > 1`; Hölder gives integrability of
   `W v conj φ`. So the Bochner integral in `formSesq` is not a junk value (this fact is not
   proved in the file).

3. Operator and eigenvalues without the spectral theorem. `H_{-W}` is not constructed. A
   negative eigenpair `(v, E)` is a form eigenfunction: `v ∈ H¹` and
   `h(v, φ) = E ⟨v, φ⟩` for all `φ ∈ H¹`; for the self-adjoint operator associated with a
   closed bounded-below form this is equivalent to `H v = E v`. The excerpt states the
   negative spectrum is discrete, so negative spectrum = negative eigenvalues of finite
   multiplicity; I rely on that and do not model the essential spectrum.

4. `Tr (H_{-W})_-^γ` with multiplicities, possibly infinite: `negMoment` is a supremum in
   `ℝ≥0∞` over all finite L²-orthonormal families of negative eigenfunctions of
   `Σ |E_i|^γ`. It equals the multiplicity-counted sum (finite or `∞`): eigenvectors for
   different eigenvalues are automatically orthogonal, an orthonormal family in one eigenspace
   has at most `dim` members, and finite partial sums exhaust the series. Orthonormality also
   makes a.e.-equal duplicates count once. `|E_i|^γ` uses `Real.rpow` with positive base.

5. The class of potentials: `W : ℝ → ℝ` pointwise `≥ 0` and `MemLp W (ofReal (γ + 1/2))`.
   Using a pointwise nonnegative representative loses nothing (a.e. modification of `W`
   changes neither the form nor the integral). `∫ W^{γ+1/2}` is a lower Lebesgue integral
   `potIntegral`, finite on the class; `W ≢ 0` is `¬ W =ᵐ 0`, which makes it positive, so the
   ratio in `optConst` never divides by `0` or `∞` (and `ℝ≥0∞` division of `∞` by a finite
   positive number is `∞`, matching "allowed to be infinite").

6. `L_{γ,1}` and `L^{(1)}_{γ,1}` are suprema in `ℝ≥0∞` (no junk for unbounded or empty sets).
   "Optimal constant when only the lowest eigenvalue is retained": numerator `|λ_1|^γ` if
   `λ_1 < 0`, else `0`; written as the supremum of `|E|^γ` over normalized negative
   eigenpairs, which by discreteness is `|λ_1|^γ`. (An alternative reading via the
   variational infimum `inf h[v]` over normalized `v` agrees under discreteness.)

7. `L^{cl}_{γ,1}`: both printed forms are defined; `mainConst` uses the integral form, and a
   separate theorem equates the two forms for `γ > 0` (at `γ = 0` Lean's `0^0 = 1` would make
   the integrand the constant `1`; for `γ > 1/2` this never matters). `max (1 - ξ²) 0 ≥ 0`, so
   `rpow` has a nonnegative base; `Real.Gamma` is evaluated at positive arguments; `√π > 0`.
   The base `(γ - 1/2)/(γ + 1/2)` of the power in `mainConst` is positive for `γ > 1/2`.

8. "Equality is attained by W": I read it as: `W` is admissible and nonzero, and
   `Tr (H_{-W})_-^γ` equals the right side of `(eq:main)` exactly (finite on both sides).
   I did not add that the trace is a single eigenvalue (that is not said in the theorem).
   `sech² (r x)` is written `(1 / cosh (r x))²`; `r = (γ - 1/2)⁻¹` is finite and positive
   for `γ > 1/2`.

9. "The constant is optimal and equals `L^{(1)}_{γ,1}`" is split into `optConst γ = C` and
   `oneBoundConst γ = C`, with `C = ofReal (mainConst γ)`. The abstract sentence is stated as
   `optConst = oneBoundConst` together with the inequality using `oneBoundConst` and all
   eigenvalues.

10. Range of `γ`: open interval `1/2 < γ < 3/2` everywhere except the `L^{cl}` identity.
    The exponent `γ + 1/2 > 1` is passed through `ENNReal.ofReal`.
-/
