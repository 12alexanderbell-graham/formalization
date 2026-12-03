import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
# Reader C, target O133: sharp one-dimensional Lieb–Thirring constants

Reading of the introduction excerpt `liebthirring/sources/liebthirring.tex` and the
macro lines. Statements only; every proof is `sorry`.
-/

noncomputable section

namespace ReaderC

open MeasureTheory
open scoped ENNReal ComplexConjugate
open Classical

/-! ### The Sobolev space H¹(ℝ)

An element of H¹(ℝ) is a pair `(val, der)` of L² functions, where `der` is a weak
derivative of `val`: for every smooth compactly supported test function `φ`,
`∫ val φ' = - ∫ der φ`. The weak derivative is unique only almost everywhere; the
pair records one representative, and all integrals below do not depend on the choice. -/

/-- An element of H¹(ℝ), with a chosen weak derivative. -/
structure H1 where
  val : ℝ → ℂ
  der : ℝ → ℂ
  memL2 : MemLp val 2 volume
  memL2der : MemLp der 2 volume
  weak : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, val x * _root_.deriv φ x = -∫ x, der x * φ x

/-- The L²(ℝ) inner product `⟨u, φ⟩ = ∫ u conj φ` (linear in `u`, antilinear in `φ`). -/
def ip (u φ : H1) : ℂ :=
  ∫ x, u.val x * (starRingEnd ℂ) (φ.val x)

/-- The sesquilinear form of `H_{-W}`: `b_W(u, φ) = ∫ u' conj(φ') - ∫ W u conj(φ)`. -/
def bForm (W : ℝ → ℝ) (u φ : H1) : ℂ :=
  (∫ x, u.der x * (starRingEnd ℂ) (φ.der x))
    - ∫ x, (W x : ℂ) * u.val x * (starRingEnd ℂ) (φ.val x)

/-- The quadratic form `h_{-W}[u] = ∫ |u'|² - ∫ W |u|²` (real-valued). -/
def qForm (W : ℝ → ℝ) (u : H1) : ℝ :=
  (∫ x, ‖u.der x‖ ^ 2) - ∫ x, W x * ‖u.val x‖ ^ 2

/-- The class of potentials: `0 ≤ W` almost everywhere and `W ∈ L^{γ+1/2}(ℝ)`.
The exponent is written `ENNReal.ofReal (γ + 1/2)`. -/
def WClass (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ W x) ∧ MemLp W (ENNReal.ofReal (γ + 1 / 2)) volume

/-- A complete system of eigenfunctions of `H_{-W}` for the negative spectrum, with
eigenvalues `eval i < 0` and orthonormal eigenfunctions `efun i`, indexed by `ι`.

Eigenfunction: `b_W(v_i, φ) = λ_i ⟨v_i, φ⟩` for all `φ ∈ H¹`.

Completeness for the negative spectrum: for every `μ < 0` and every eigenfunction `u`
with eigenvalue `μ`, Parseval holds in the subfamily with eigenvalue `μ`. This says
`u` lies in the closed span of `{v_i | λ_i = μ}`. Together with the eigenfunction condition,
the subfamily with `λ_i = μ` is an orthonormal basis of the eigenspace, so each `μ` occurs
with multiplicity equal to the dimension of its eigenspace. No spectral theorem is used. -/
structure NegEigSystem (W : ℝ → ℝ) (ι : Type) where
  eval : ι → ℝ
  efun : ι → H1
  neg : ∀ i, eval i < 0
  eig : ∀ i (φ : H1), bForm W (efun i) φ = (eval i : ℂ) * ip (efun i) φ
  orth : ∀ i j, ip (efun i) (efun j) = if i = j then 1 else 0
  complete : ∀ (μ : ℝ) (u : H1), μ < 0 →
    (∀ φ : H1, bForm W u φ = (μ : ℂ) * ip u φ) →
    ∫⁻ x, ENNReal.ofReal (‖u.val x‖ ^ 2)
      = ∑' i, if eval i = μ then ENNReal.ofReal (‖ip (efun i) u‖ ^ 2) else 0

/-- `T = Tr(H_{-W})_-^γ`: `T` is `∑ |λ_j|^γ` over the negative eigenvalues of `H_{-W}`
with multiplicity, given by some complete system. The sum lives in `ℝ≥0∞`, so an infinite
sum is allowed. -/
def TraceMoment (γ : ℝ) (W : ℝ → ℝ) (T : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (S : NegEigSystem W ι), T = ∑' i, ENNReal.ofReal (|S.eval i| ^ γ)

/-- `T` is the one-bound-state term: `|λ|^γ` for the lowest eigenvalue `λ` of `H_{-W}`. -/
def OneBoundTerm (γ : ℝ) (W : ℝ → ℝ) (T : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (S : NegEigSystem W ι) (i : ι),
    (∀ j, S.eval i ≤ S.eval j) ∧ T = ENNReal.ofReal (|S.eval i| ^ γ)

/-- `∫ W^{γ+1/2}` (the denominator). -/
def momentW (γ : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ x, W x ^ (γ + 1 / 2)

/-- Semiclassical constant, first printed form `(1/(2π)) ∫ (1 - ξ²)_+^γ dξ`. -/
def lclCl (γ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ

/-- Semiclassical constant, second printed form `Γ(γ+1) / (2 √π Γ(γ+3/2))`. -/
def lclGamma (γ : ℝ) : ℝ :=
  Real.Gamma (γ + 1) / (2 * Real.sqrt Real.pi * Real.Gamma (γ + 3 / 2))

/-- Right-hand constant of (eq:main): `2 ((γ-1/2)/(γ+1/2))^(γ-1/2) L^cl_{γ,1}`. -/
def cRHS (γ : ℝ) : ℝ :=
  2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) * lclCl γ

/-- The optimal constant `L_{γ,1}`: the supremum over nonzero `0 ≤ W ∈ L^{γ+1/2}` of
`Tr(H_{-W})_-^γ / ∫ W^{γ+1/2}`, with all negative eigenvalues included. -/
def Lopt (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (T : ℝ≥0∞) (_ : WClass γ W) (_ : ¬ ∀ᵐ x ∂volume, W x = 0)
    (_ : TraceMoment γ W T), T / ENNReal.ofReal (momentW γ W)

/-- The one-bound-state constant `L^{(1)}_{γ,1}`: the same supremum, with only the lowest
eigenvalue retained. -/
def Lone (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : ℝ → ℝ) (T : ℝ≥0∞) (_ : WClass γ W) (_ : ¬ ∀ᵐ x ∂volume, W x = 0)
    (_ : OneBoundTerm γ W T), T / ENNReal.ofReal (momentW γ W)

/-- The equality potential `W(x) = (r+1) sech²(rx)` with `r = (γ - 1/2)⁻¹`. -/
def sechPot (γ : ℝ) (x : ℝ) : ℝ :=
  ((γ - 1 / 2)⁻¹ + 1) / Real.cosh ((γ - 1 / 2)⁻¹ * x) ^ 2

/-! ### Theorems -/

/-- The inequality (eq:main) for every `1/2 < γ < 3/2` and every `0 ≤ W ∈ L^{γ+1/2}`,
for every complete negative eigen-system of `H_{-W}`. -/
theorem reading_main_inequality (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) (W : ℝ → ℝ)
    (hW : WClass γ W) (T : ℝ≥0∞) (hT : TraceMoment γ W T) :
    T ≤ ENNReal.ofReal (cRHS γ) * ENNReal.ofReal (momentW γ W) := sorry

/-- The constant in (eq:main) is optimal: `L_{γ,1}` equals the right-hand constant. -/
theorem reading_constant_optimal (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) :
    Lopt γ = ENNReal.ofReal (cRHS γ) := sorry

/-- The right-hand constant equals the one-bound-state constant `L^{(1)}_{γ,1}`. -/
theorem reading_constant_equals_one_bound (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) :
    ENNReal.ofReal (cRHS γ) = Lone γ := sorry

/-- Abstract's sentence: the optimal constant (all negative eigenvalues included) is the
one-bound-state constant. -/
theorem reading_abstract_optimal_is_one_bound (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) :
    Lopt γ = Lone γ := sorry

/-- Equality is attained by `W(x) = (r+1) sech²(rx)`, `r = (γ-1/2)⁻¹`: this `W` lies in the
class and some complete negative eigen-system of `H_{-W}` has trace moment equal to the
right-hand side of (eq:main). -/
theorem reading_equality_attained (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) :
    WClass γ (sechPot γ) ∧
      ∃ T : ℝ≥0∞, TraceMoment γ (sechPot γ) T ∧
        T = ENNReal.ofReal (cRHS γ) * ENNReal.ofReal (momentW γ (sechPot γ)) := sorry

/-- The two printed forms of the semiclassical constant agree. -/
theorem reading_lcl_two_forms (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) :
    lclCl γ = lclGamma γ := sorry

/-- For `W` in the class and `u ∈ H¹(ℝ)`, the form integrals are finite, so `qForm` and
`bForm` take their intended values (Hölder with `W ∈ L^{γ+1/2}` and `|u|² ∈ L^1 ∩ L^∞`). -/
theorem reading_form_well_defined (γ : ℝ) (hγ : 1 / 2 < γ ∧ γ < 3 / 2) (W : ℝ → ℝ)
    (hW : WClass γ W) (u : H1) :
    Integrable (fun x => W x * ‖u.val x‖ ^ 2) volume := sorry

end ReaderC

end

/-
## Ambiguities and choices (Reader C, O133)

1. H¹(ℝ): Mathlib has no Sobolev space on ℝ. `H1` is a structure of L² functions
   `val` with an L² weak derivative `der`, with the weak derivative condition for
   every smooth compactly supported test function. The weak derivative is chosen as a
   field, not by `Classical.choose`, so no existence claim is hidden. The integrals in
   `bForm` and `qForm` do not depend on the representative of `der` (equal a.e.).
2. Form and operator: `H_{-W}` is not built as an operator. It is characterised by its
   quadratic form `qForm` and sesquilinear form `bForm`, which is what the excerpt
   defines. Eigenfunctions are elements `u : H1` with `bForm W u φ = μ ⟨u, φ⟩` for all `φ`.
3. Well-definedness of the form: for `γ` in the open interval `(1/2, 3/2)` and `W` in the
   class, `W ∈ L^p` with `p = γ + 1/2 > 1`. For `u ∈ H¹(ℝ)`, `|u|²` is in `L¹ ∩ L^∞`, so it
   is in `L^{p'}` with `p' = p/(p-1)`. Hölder gives `∫ W |u|² < ∞`. The Bochner integrals in
   `bForm` and `qForm` are therefore of integrable functions and do not default to 0.
   `reading_form_well_defined` states this. The `W`-class is `0 ≤ W` a.e. plus `L^p`.
4. Negative eigenvalues with multiplicity: `NegEigSystem W ι` is a family indexed by `ι : Type`.
   Its eigenvalues are negative. The `complete` field makes the family an orthonormal basis
   of each negative eigenspace, so multiplicity is the dimension of the eigenspace. The sum
   `∑' i, ENNReal.ofReal (|λ_i|^γ)` lives in `ℝ≥0∞`, so an infinite family or an infinite
   sum gives `⊤`, not a junk value. `|λ|^γ` with `λ < 0` has base `> 0`, so `Real.rpow`
   is not junk.
5. No spectral theorem: the trace moment is a relation `TraceMoment γ W T`, meaning that
   some complete negative eigen-system has `T` as its trace sum. The statements quantify
   over all such systems. If a system did not exist, the statements would be vacuous. The
   eigenvalue sum is unique up to reindexing, and existence is part of the excerpt's
   framework (the excerpt says the negative spectrum is discrete), but no existence theorem
   is stated here.
6. `L_{γ,1}` and `L^{(1)}_{γ,1}` are `iSup` in `ℝ≥0∞`. The iSup is over
   `W`, `T`, and proofs of the side conditions (in the class, `W` not a.e. zero, and the
   trace/one-bound relation). `ℝ≥0∞` has no junk for unbounded sets; `∞` is allowed. The
   ratio `T / ENNReal.ofReal (∫ W^p)` has denominator `> 0` for nonzero `W` in the class
   (positive integral, finite since `W ∈ L^p`). So the division by 0 (junk) is excluded.
7. `W ≠ 0`: "W not identically zero" is `¬ ∀ᵐ x, W x = 0`, which is the same as
   "not almost everywhere zero" for `L^p` classes.
8. `∫ W^{γ+1/2}`: `Real.rpow` with a base that is `≥ 0` almost everywhere. A negative base is
   possible only on a null set, which does not change the integral. The `WClass` condition
   excludes it a.e.
9. Lone's one-bound term: `OneBoundTerm γ W T` picks an index `i` whose eigenvalue is `≤` all
   others, so it is the lowest eigenvalue, with `T = |λ_min|^γ`. The non-existence of
   negative eigenvalues gives no term and no contribution to the sup.
10. Semiclassical constant: `lclCl` uses `(1/(2π)) ∫ (max (1-ξ²) 0)^γ`, and `max … 0 ≥ 0`, so
    `Real.rpow` is not junk. `lclGamma` uses `Real.Gamma`, which is defined for positive
    arguments (`γ+1 > 0`, `γ+3/2 > 0` on the range). The integral `∫ (1-ξ²)_+^γ` is over a
    compact interval with a bounded integrand, so it is integrable (no junk).
11. Equality potential: `sechPot γ x = (r+1) / cosh(r x)²` with `r = (γ-1/2)⁻¹` (`γ > 1/2`).
    `cosh ≥ 1` gives no division by zero. "Attained" is: `W` is in the class, and some complete
    negative eigen-system of `H_{-W}` has trace moment equal to the right-hand side of (eq:main).
    Uniqueness of optimizers is not claimed (the excerpt says it does not classify them).
12. Exponent conventions: `γ + 1/2` and `γ - 1/2` in `cRHS` and `sechPot` are real numbers
    (the rpow exponent), and the base `(γ-1/2)/(γ+1/2)` is positive for `γ > 1/2`.
13. Universe/index: `ι : Type` only. An eigen-system is countable (orthonormal in separable L²),
    so `Type` is enough. This is not a restriction on the statements.
-/

end WrapC
