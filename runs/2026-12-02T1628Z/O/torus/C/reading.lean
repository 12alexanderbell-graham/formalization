import Mathlib

namespace ReaderC

open MeasureTheory
open scoped Classical

/-! # The three-torus, the Koopman operator, and the claims O116

Reading of `torus/sources/torus.tex` (abstract and the introduction up to the statement of
the main theorem).

Representation choices.
* The torus `𝕋³` (the cube of the real line modulo the integers) is `Torus := Fin 3 → AddCircle (1 : ℝ)`. The circle `AddCircle 1` needs the
  positivity fact `0 < 1`, supplied by the instance `fact_one_pos` below.
* Normalized Lebesgue measure `μ` on `𝕋³` is the product of normalized Haar measures
  `AddCircle.haarAddCircle` (total mass one on each factor), so `μ (univ) = 1`.
* Smoothness: a map `T : 𝕋³ ≃ 𝕋³` (an `Equiv.Perm`, so bijective with bijective inverse) is a
  `C^∞` diffeomorphism when it has `C^∞` lifts `Φ, Ψ : ℝ³ → ℝ³` (`ContDiff ℝ ⊤`) with
  `T ∘ π = π ∘ Φ` and `T⁻¹ ∘ π = π ∘ Ψ`, where `π : ℝ³ → 𝕋³` is the quotient map. Such lifts are
  automatically `ℤ³`-equivariant up to `ℤ³`, so this is the usual notion of a smooth map of the torus.
  Mathlib's manifold structure on `AddCircle` was not used.
* Volume-preserving: `MeasurePreserving T μ μ`.
* `L²(𝕋³, μ)` is `Lp ℂ 2 μ`. "Mean zero" (`L²₀`) is `∫ g = 0` (`MeanZero`); this is the integral of an
  `L²` class, which is integrable on a probability space, so no junk value enters.
  "Real function `f ∈ L²₀`" is `(f x).im = 0` almost everywhere, together with `MeanZero f`.
* Koopman operator: `koopman T g = g ∘ T` for measure-preserving `T`, given by
  `Lp.compMeasurePreserving`. For a non-measure-preserving `T` the definition returns `0`
  (a choice, never used in the statements below, where `T` is always measure-preserving).
* `Tⁿ` for `n : ℤ` is the power `T ^ n` in the group `Equiv.Perm 𝕋³`, which handles negative `n`
  through the inverse. Its Koopman operator `koopman ⇑(T ^ n)` is `U_T ^ n`.
* "The orbit `{f ∘ Tⁿ : n ∈ ℤ}` is an orthonormal basis of `L²₀`": we state
  (i) `Orthonormal ℂ` of the orbit (all elements lie in `L²₀`, so orthonormality in `L²` is the
  required statement), and (ii) completeness in `L²₀`: every `g` of mean zero orthogonal to the whole
  orbit is `0`. Given (i) and orbit in `L²₀`, (ii) is equivalent to the closed span of the orbit being
  all of `L²₀`, so this is an orthonormal basis of the closed subspace `L²₀`.
* Ergodicity: Mathlib's `Ergodic T μ` (measure-preserving and trivial invariant sets).
* The unitary equivalence with multiplication by the coordinate `w` on `L²(S¹, m)` is written as
  `HasSimpleLebesgueSpectrumOnMeanZero`: there is a map `W : L²(𝕋³) → L²(S¹)` which is linear and
  isometric on mean-zero classes and onto `L²(S¹)` (so a unitary `L²₀ → L²(S¹)`), and satisfies
  `W (U_T g) = w · W g` almost everywhere, for mean-zero `g`. Here `S¹ = AddCircle 1` with
  `m = AddCircle.haarAddCircle` (normalized), and `w (s) = AddCircle.toCircle s`, the coordinate
  `exp(2πi s)`. `AddCircle.toCircle` is Mathlib's identification of the circle `ℝ` modulo the integers with the unit circle.
  Here `W` is a function of all of `L²(𝕋³)`; its values off `L²₀` are not constrained.
-/

/-- Needed to use `AddCircle 1` with its Haar measure and measure space. -/
instance fact_one_pos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The three-torus `(ℝ/ℤ)³`. -/
abbrev Torus : Type := Fin 3 → AddCircle (1 : ℝ)

/-- Quotient map `ℝ³ → 𝕋³`. -/
def proj (x : Fin 3 → ℝ) : Torus :=
  fun i => (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ))

/-- Normalized Lebesgue (Haar) measure on `𝕋³`. -/
noncomputable def μT : Measure Torus :=
  Measure.pi fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))

/-- Normalized Haar measure on the circle `S¹ = ℝ/ℤ`. -/
noncomputable def mS1 : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

/-- `g` has integral zero (so `g` lies in `L²₀`). -/
def MeanZero (g : Lp ℂ 2 μT) : Prop :=
  ∫ x, g x ∂μT = 0

/-- Koopman operator `g ↦ g ∘ T` on `L²(𝕋³, μ)`; for a non-measure-preserving `T` it is `0`
(a choice; every statement below uses measure-preserving `T`). -/
noncomputable def koopman (T : Torus → Torus) (g : Lp ℂ 2 μT) : Lp ℂ 2 μT :=
  if h : MeasurePreserving T μT μT then Lp.compMeasurePreserving T h g else 0

/-- `T : 𝕋³ ≃ 𝕋³` is a `C^∞` diffeomorphism: it has `C^∞` lifts of itself and of its inverse. -/
def IsSmoothTorusDiffeo (T : Equiv.Perm Torus) : Prop :=
  ∃ Φ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) Φ ∧ ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
    (∀ x, T (proj x) = proj (Φ x)) ∧ (∀ x, T.symm (proj x) = proj (Ψ x))

/-- The orbit `{f ∘ Tⁿ : n ∈ ℤ}` (as the Koopman images `U_{Tⁿ} f`) is an orthonormal basis of
`L²₀`: orthonormal, and every mean-zero class orthogonal to all orbit elements is zero. -/
def IsOrbitBasisOfMeanZero (T : Equiv.Perm Torus) (f : Lp ℂ 2 μT) : Prop :=
  Orthonormal ℂ (fun n : ℤ => koopman ⇑(T ^ n) f) ∧
  ∀ g : Lp ℂ 2 μT, MeanZero g →
    (∀ n : ℤ, inner ℂ (koopman ⇑(T ^ n) f) g = 0) → g = 0

/-- The Koopman operator of `T` on mean-zero `L²` is unitarily equivalent to multiplication by the
coordinate `w` on `L²(S¹, m)`. -/
def HasSimpleLebesgueSpectrumOnMeanZero (T : Equiv.Perm Torus) : Prop :=
  ∃ W : Lp ℂ 2 μT → Lp ℂ 2 mS1,
    (∀ g h : Lp ℂ 2 μT, MeanZero g → MeanZero h → ∀ a b : ℂ,
        W (a • g + b • h) = a • W g + b • W h) ∧
    (∀ g : Lp ℂ 2 μT, MeanZero g → ‖W g‖ = ‖g‖) ∧
    (∀ k : Lp ℂ 2 mS1, ∃ g : Lp ℂ 2 μT, MeanZero g ∧ W g = k) ∧
    (∀ g : Lp ℂ 2 μT, MeanZero g →
        ∀ᵐ s ∂mS1, W (koopman ⇑T g) s = ((AddCircle.toCircle s : Circle) : ℂ) * W g s)

/-- Theorem, first sentence: there exist a `C^∞` volume-preserving diffeomorphism `T` and a real
`f ∈ L²₀` such that `{f ∘ Tⁿ : n ∈ ℤ}` is an orthonormal basis of `L²₀`. -/
theorem reading_main_orbit_basis :
    ∃ (T : Equiv.Perm Torus) (f : Lp ℂ 2 μT),
      IsSmoothTorusDiffeo T ∧ MeasurePreserving ⇑T μT μT ∧
      (∀ᵐ x ∂μT, (f x).im = 0) ∧ MeanZero f ∧ IsOrbitBasisOfMeanZero T f := by
  sorry

/-- "Consequently `T` is ergodic." -/
theorem reading_consequently_ergodic (T : Equiv.Perm Torus) (f : Lp ℂ 2 μT)
    (hT : IsSmoothTorusDiffeo T) (hMP : MeasurePreserving ⇑T μT μT)
    (hreal : ∀ᵐ x ∂μT, (f x).im = 0) (hmz : MeanZero f)
    (hONB : IsOrbitBasisOfMeanZero T f) :
    Ergodic ⇑T μT := by
  sorry

/-- "`U_T` on this space is unitarily equivalent to multiplication by the coordinate `w` on
`L²(S¹, m)`." -/
theorem reading_unitary_equivalence (T : Equiv.Perm Torus) (f : Lp ℂ 2 μT)
    (hT : IsSmoothTorusDiffeo T) (hMP : MeasurePreserving ⇑T μT μT)
    (hreal : ∀ᵐ x ∂μT, (f x).im = 0) (hmz : MeanZero f)
    (hONB : IsOrbitBasisOfMeanZero T f) :
    HasSimpleLebesgueSpectrumOnMeanZero T := by
  sorry

/-- Abstract, second sentence: there is a `C^∞` diffeomorphism of `𝕋³` preserving standard volume
whose Koopman operator has simple Lebesgue spectrum on the entire mean-zero `L²` space. -/
theorem reading_abstract_second_sentence :
    ∃ T : Equiv.Perm Torus,
      IsSmoothTorusDiffeo T ∧ MeasurePreserving ⇑T μT μT ∧
      HasSimpleLebesgueSpectrumOnMeanZero T := by
  sorry

end ReaderC
