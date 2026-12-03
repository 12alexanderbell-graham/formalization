import Mathlib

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
