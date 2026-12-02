import Mathlib

open MeasureTheory
open scoped ContDiff ENNReal

namespace ReaderB

/-- 𝕋³ = (ℝ/ℤ)³ : functions `Fin 3 → UnitAddCircle`. -/
abbrev Torus3 : Type := Fin 3 → UnitAddCircle

/-- Quotient map ℝ³ → 𝕋³. -/
def torusProj (x : Fin 3 → ℝ) : Torus3 := fun i => ((x i : ℝ) : UnitAddCircle)

/-- A map of 𝕋³ is C^∞ if it has a C^∞ lift to ℝ³ (smooth structure of the quotient). -/
def IsSmoothTorusMap (T : Torus3 → Torus3) : Prop :=
  ∃ F : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ ∞ F ∧ ∀ x, T (torusProj x) = torusProj (F x)

/-- C^∞ diffeomorphism: a bijection (`Equiv.Perm`) smooth with smooth inverse. -/
def IsSmoothDiffeo (T : Equiv.Perm Torus3) : Prop :=
  IsSmoothTorusMap T ∧ IsSmoothTorusMap T.symm

/-- μ: normalized Lebesgue (Haar) measure on 𝕋³ (product of the length-1 circle measures). -/
noncomputable def μ : Measure Torus3 := volume

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

/-- Mean zero for an `L²` class (the integral is of any representative). -/
noncomputable def MeanZero (g : Lp ℂ 2 μ) : Prop := ∫ x, g x ∂μ = 0

/-- L²₀(𝕋³, μ) as a submodule of `Lp ℂ 2 μ`. -/
noncomputable def L20 : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | MeanZero g}
  zero_mem' := by
    show ∫ x, (0 : Lp ℂ 2 μ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ)]
    simp
  add_mem' := by
    intro a b ha hb
    have ia : Integrable a μ := (Lp.memLp a).integrable (by norm_num)
    have ib : Integrable b μ := (Lp.memLp b).integrable (by norm_num)
    show ∫ x, (a + b : Lp ℂ 2 μ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_add a b)]
    have : ∫ x, (⇑a + ⇑b) x ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ := integral_add ia ib
    rw [this]
    have ha' : ∫ x, a x ∂μ = 0 := ha
    have hb' : ∫ x, b x ∂μ = 0 := hb
    rw [ha', hb']; simp
  smul_mem' := by
    intro c a ha
    show ∫ x, (c • a : Lp ℂ 2 μ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_smul c a)]
    have : ∫ x, (c • ⇑a) x ∂μ = c • ∫ x, a x ∂μ := integral_smul c _
    rw [this]
    have ha' : ∫ x, a x ∂μ = 0 := ha
    rw [ha']; simp

/-- Koopman operator `U_T g = g ∘ T` on `L²` (for measure-preserving `T`). -/
noncomputable def koopman (T : Equiv.Perm Torus3) (hT : MeasurePreserving T μ μ) :
    Lp ℂ 2 μ → Lp ℂ 2 μ :=
  fun g => Lp.compMeasurePreserving T hT g

/-- `f` real, orbit `e n = f ∘ Tⁿ` (n ∈ ℤ, via `zpow` in `Equiv.Perm`), `e` an orthonormal
basis of L²₀: each `e n` mean zero, orthonormal, and closure of span contains every
mean-zero element. -/
def OrbitBasis (T : Equiv.Perm Torus3) (f : Torus3 → ℝ) (e : ℤ → Lp ℂ 2 μ) : Prop :=
  (∀ n : ℤ, e n =ᵐ[μ] fun x => ((f ((T ^ n) x) : ℝ) : ℂ)) ∧
  (∀ n, MeanZero (e n)) ∧
  Orthonormal ℂ e ∧
  ∀ g : Lp ℂ 2 μ, MeanZero g → g ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure

/-- Unitary equivalence of `U_T|L²₀` with multiplication by `w` on `L²(S¹, m)`,
for a given normalized Haar measure `m` on the circle. -/
def UnitarilyEquivToMultiplication (T : Equiv.Perm Torus3) (hT : MeasurePreserving T μ μ) : Prop :=
  ∀ (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m],
    ∃ V : L20 ≃ₗᵢ[ℂ] Lp ℂ 2 m, ∀ g : L20, ∃ h : L20,
      (h : Lp ℂ 2 μ) = koopman T hT g ∧
      (V h : Circle → ℂ) =ᵐ[m] fun z => (z : ℂ) * (V g : Circle → ℂ) z

/-- Theorem, first sentence. -/
theorem readingMainExistence :
    ∃ T : Equiv.Perm Torus3, IsSmoothDiffeo T ∧ MeasurePreserving T μ μ ∧
      ∃ (f : Torus3 → ℝ) (e : ℤ → Lp ℂ 2 μ), OrbitBasis T f e := sorry

/-- "Consequently T is ergodic." -/
theorem readingErgodic (T : Equiv.Perm Torus3) (hT : MeasurePreserving T μ μ)
    (f : Torus3 → ℝ) (e : ℤ → Lp ℂ 2 μ) (h : OrbitBasis T f e) : Ergodic T μ := sorry

/-- "U_T on this space is unitarily equivalent to multiplication by w on L²(S¹,m)". -/
theorem readingUnitaryEquivalence (T : Equiv.Perm Torus3) (hT : MeasurePreserving T μ μ)
    (f : Torus3 → ℝ) (e : ℤ → Lp ℂ 2 μ) (h : OrbitBasis T f e) :
    UnitarilyEquivToMultiplication T hT := sorry

/-- Abstract, second sentence: a smooth volume-preserving diffeo whose Koopman operator on
the whole mean-zero space is unitarily equivalent to multiplication by w (simple Lebesgue
spectrum). -/
theorem readingAbstract :
    ∃ (T : Equiv.Perm Torus3) (hT : MeasurePreserving T μ μ), IsSmoothDiffeo T ∧
      UnitarilyEquivToMultiplication T hT := sorry

/-!
Ambiguities and choices.
* Torus: `Fin 3 → UnitAddCircle`; measure: Mathlib `volume` (product of circle measures of
  total mass one), named `μ`; it is a probability measure.
* Smoothness: via `ContDiff ℝ ∞` lifts to ℝ³ commuting with the projection (equivalent to
  smoothness on the quotient manifold, avoids needing a manifold structure on `AddCircle`).
  A diffeomorphism is an `Equiv.Perm` with both it and its inverse smooth in this sense.
* Volume preserving: `MeasurePreserving T μ μ`, separate from smoothness.
* L²₀: submodule of `Lp ℂ 2 μ` of classes with integral zero (integral of a representative;
  integrable since μ is finite, so no junk 0 from non-integrability).
* Real f: `f : Torus3 → ℝ` cast to ℂ; the link to the L² class `e n` is almost-everywhere
  equality (unavoidable with `Lp` classes). Tⁿ for negative n is `zpow` in `Equiv.Perm`
  (inverse iterates); T⁰ = id so e 0 ≈ f; "f ∈ L²₀" is `MeanZero (e 0)`.
* Orthonormal basis of L²₀: `Orthonormal ℂ e`, each `e n` mean zero, and every mean-zero
  class lies in the topological closure of the span (complete). Orthonormal in `Lp ℂ 2` uses
  the L² inner product.
* Ergodic: Mathlib `Ergodic T μ` (invariant sets null or conull).
* Koopman: `Lp.compMeasurePreserving`, needing the measure-preserving hypothesis.
* S¹: Mathlib `Circle`, m any Haar probability measure (unique, so is "normalized Haar").
  Unitary equivalence: linear isometric equivalence `L20 ≃ₗᵢ[ℂ] Lp ℂ 2 m` with
  V(U g) = z·V g a.e.; the existence of `h : L20` with coe h = U g also says L²₀ is invariant.
* "Consequently" theorems take the orthonormal-basis property as hypothesis (plus
  measure-preservation, needed to form U_T); readingAbstract is the existential spectral form.
-/

end ReaderB
