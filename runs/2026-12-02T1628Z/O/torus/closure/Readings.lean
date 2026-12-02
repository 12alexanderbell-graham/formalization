import Mathlib

/-! Target O, run 2026-12-02T1628Z: readers A, B, C of torus, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/torus/A/reading.lean

/-!
# Blind reading (reader A): a smooth three-torus diffeomorphism with simple Lebesgue spectrum

Source: `torus/sources/torus.tex` (abstract and introduction, Theorem `thm:main`).

* The three-torus is `Fin 3 → UnitAddCircle` (each factor is `ℝ` modulo `ℤ`), with the product
  of Mathlib's `volume` on `UnitAddCircle` (Haar measure of total mass one): normalized Lebesgue.
* A `C^∞` diffeomorphism is a bijection `T` such that `T` and its inverse both have
  `C^∞` lifts `ℝ³ → ℝ³` through the quotient map.
* `L²₀` is the submodule of `Lp ℂ 2 μ` of classes with integral zero.
* `T ^ n` for `n : ℤ` is the power in the group `Equiv.Perm` of the torus.
-/

namespace ReaderA

open MeasureTheory
open scoped ContDiff

/-! ## The torus, its measure, smooth diffeomorphisms -/

/-- The three-torus `𝕋³ = (ℝ/ℤ)³`. -/
abbrev Torus3 : Type := Fin 3 → UnitAddCircle

/-- Normalized Lebesgue (Haar) measure on `𝕋³`: the product of the Haar probability measures on
the three circle factors (Mathlib's `volume` on `UnitAddCircle` has total mass one). -/
noncomputable abbrev μ : Measure Torus3 := volume

/-- The covering map `ℝ³ → 𝕋³`, coordinatewise reduction modulo `ℤ`. -/
def proj (x : Fin 3 → ℝ) : Torus3 := fun i => ((x i : ℝ) : UnitAddCircle)

/-- `T` is a `C^∞` diffeomorphism of `𝕋³`: `T` is a bijection and both `T` and `T⁻¹` lift
through `proj` to `C^∞` maps `ℝ³ → ℝ³`. -/
def IsSmoothDiffeo (T : Equiv.Perm Torus3) : Prop :=
  ∃ F G : (Fin 3 → ℝ) → (Fin 3 → ℝ),
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    (∀ x, T (proj x) = proj (F x)) ∧ (∀ x, T.symm (proj x) = proj (G x))

/-! ## The mean-zero L² space -/

/-- `L²₀(𝕋³, μ)`: complex square-integrable (classes of) functions of integral zero. -/
noncomputable def L20 : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | ∫ x, (g : Torus3 → ℂ) x ∂μ = 0}
  zero_mem' := by
    show ∫ x, ((0 : Lp ℂ 2 μ) : Torus3 → ℂ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ)]
    simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [integral_congr_ae (Lp.coeFn_add f g), Pi.add_def,
      integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two),
      hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [integral_congr_ae (Lp.coeFn_smul c f), Pi.smul_def]
    simp only [smul_eq_mul]
    rw [integral_const_mul, hf, mul_zero]

/-- `f ∈ L²` is a real function: it has a real-valued representative (its imaginary part
vanishes almost everywhere). -/
def IsRealLp (f : Lp ℂ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ((f : Torus3 → ℂ) x).im = 0

/-- The bilateral orbit `n ↦ f ∘ Tⁿ` in `L²`, given that every power `Tⁿ` (`n ∈ ℤ`, power in
`Equiv.Perm`) preserves `μ`. -/
noncomputable def orbit (T : Equiv.Perm Torus3)
    (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ) : ℤ → Lp ℂ 2 μ :=
  fun n => Lp.compMeasurePreserving (⇑(T ^ n)) (hTn n) f

/-- `{f ∘ Tⁿ : n ∈ ℤ}` is an orthonormal basis of `L²₀`: the family is orthonormal and the
closure of its span is exactly `L²₀` (in particular every `f ∘ Tⁿ` lies in `L²₀`). -/
def OrbitIsONBofL20 (T : Equiv.Perm Torus3)
    (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ) : Prop :=
  Orthonormal ℂ (orbit T hTn f) ∧
    (Submodule.span ℂ (Set.range (orbit T hTn f))).topologicalClosure = L20

/-! ## Multiplication by the coordinate on the circle -/

/-- The circle `S¹` with normalized Haar measure `m`, parametrized as `UnitAddCircle`; the
coordinate is `w t = exp(2πit)` (Mathlib's `AddCircle.toCircle`). -/
noncomputable def w (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

/-- The Koopman operator `U_T g = g ∘ T` on `L²₀` is unitarily equivalent to multiplication by
`w` on `L²(S¹, m)`: there is a linear isometric equivalence `Φ : L²₀ ≃ L²(S¹, m)` with
`Φ (U_T g) = w · Φ g` (almost everywhere on the circle) for every `g ∈ L²₀`. -/
def KoopmanIsMulW (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ) : Prop :=
  ∃ Φ : L20 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure UnitAddCircle),
    ∀ g h : L20, (h : Lp ℂ 2 μ) = Lp.compMeasurePreserving (⇑T) hT (g : Lp ℂ 2 μ) →
      ((Φ h : Lp ℂ 2 (volume : Measure UnitAddCircle)) : UnitAddCircle → ℂ)
        =ᵐ[volume] fun t => w t * ((Φ g : Lp ℂ 2 (volume : Measure UnitAddCircle)) t)

/-! ## The claims -/

/-- Theorem `thm:main`, first sentence: there exist a `C^∞` volume-preserving diffeomorphism
`T` of `𝕋³` and a real function `f ∈ L²₀(𝕋³, μ)` such that `{f ∘ Tⁿ : n ∈ ℤ}` is an
orthonormal basis of `L²₀(𝕋³, μ)`. -/
theorem reading_main :
    ∃ (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ)
      (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ),
      IsSmoothDiffeo T ∧ f ∈ L20 ∧ IsRealLp f ∧ OrbitIsONBofL20 T hTn f := sorry

/-- "Consequently `T` is ergodic": any `T`, `f` as in the theorem has `T` ergodic. -/
theorem reading_ergodic (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ)
    (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ)
    (hsmooth : IsSmoothDiffeo T) (hf : f ∈ L20) (hreal : IsRealLp f)
    (honb : OrbitIsONBofL20 T hTn f) :
    Ergodic (⇑T) μ := sorry

/-- "… and `U_T` on this space is unitarily equivalent to multiplication by the coordinate `w`
on `L²(S¹, m)`", for any `T`, `f` as in the theorem. -/
theorem reading_unitary (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ)
    (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ)
    (hsmooth : IsSmoothDiffeo T) (hf : f ∈ L20) (hreal : IsRealLp f)
    (honb : OrbitIsONBofL20 T hTn f) :
    KoopmanIsMulW T hT := sorry

/-- The whole theorem in one existential statement. -/
theorem reading_main_full :
    ∃ (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ)
      (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ) (f : Lp ℂ 2 μ),
      IsSmoothDiffeo T ∧ f ∈ L20 ∧ IsRealLp f ∧ OrbitIsONBofL20 T hTn f ∧
      Ergodic (⇑T) μ ∧ KoopmanIsMulW T hT := sorry

/-- Abstract, second sentence: there is a `C^∞` diffeomorphism of the three-torus preserving
standard volume whose Koopman operator has simple Lebesgue spectrum on the entire mean-zero
`L²` space (simple Lebesgue spectrum read, as in the introduction, as unitary equivalence with
multiplication by `w` on `L²(S¹, m)`). -/
theorem reading_abstract :
    ∃ (T : Equiv.Perm Torus3) (hT : MeasurePreserving (⇑T) μ μ),
      IsSmoothDiffeo T ∧ KoopmanIsMulW T hT := sorry

end ReaderA

/-
## Ambiguities and choices (reader A)

1. Smoothness on the torus. I did not use Mathlib manifolds/`ContMDiff` on `AddCircle`; instead
   `T` (an `Equiv.Perm` of `Fin 3 → UnitAddCircle`) is a C-infinity diffeomorphism when both `T`
   and `T.symm` admit global C-infinity lifts `ℝ³ → ℝ³` through the coordinatewise quotient map
   `proj`. This is the standard smooth structure of `ℝ³ / ℤ³` (`proj` is a local
   diffeomorphism), and every continuous self-map of the torus has a global lift since `ℝ³` is
   simply connected, so "T and T⁻¹ are C-infinity" is exactly this condition. The lift's
   equivariance (`F (x + k) - F x ∈ ℤ³`) is automatic from `T ∘ proj = proj ∘ F` and is not
   stated. `ContDiff ℝ ∞` uses the scoped notation `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)` (smooth, not
   the analytic `ω`).

2. Measure. `μ` is Mathlib's `volume` on `Fin 3 → UnitAddCircle`, i.e. the product of the
   `AddCircle` measures, each of total mass equal to the period one: normalized Lebesgue/Haar
   measure, a probability measure.

3. Volume-preserving: `MeasurePreserving T μ μ`. For the orbit I need `Tⁿ` for all `n ∈ ℤ`;
   `Tⁿ` is the `zpow` in `Equiv.Perm`, so negative powers are iterates of `T.symm`. Composition
   of an `L²` class with `Tⁿ` (`Lp.compMeasurePreserving`) needs a proof that `Tⁿ` preserves
   `μ`; this proof `hTn` is carried as an extra existential/hypothesis. It is always true for a
   volume-preserving diffeomorphism (so it adds no real constraint), and it does not affect the
   resulting classes (proof irrelevance). `hT` is redundant with `hTn 1` but is kept as the
   literal "volume-preserving".

4. `L²₀`: the submodule of `Lp ℂ 2 μ` of classes with `∫ g dμ = 0` (the integral of a class is
   independent of the representative; on a finite measure space `L²` classes are integrable,
   so no non-integrable junk value `0` occurs). Its closedness is not needed; it follows from
   the equality with a topological closure in the ONB statement, and in any case is standard.
   It equals the orthogonal complement of the constants, the text's other description.

5. "Real function f ∈ L²₀": `f` is a complex `L²` class whose imaginary part vanishes a.e.,
   i.e. it has a real-valued representative (`IsRealLp`), plus `f ∈ L20`.

6. "Orthonormal basis of L²₀": `Orthonormal ℂ (n ↦ f ∘ Tⁿ)` in `Lp ℂ 2 μ` (the inner product
   of the submodule is the restricted one) together with "closure of the span equals `L²₀`",
   which also forces every `f ∘ Tⁿ` to lie in `L²₀`. This is the Hilbert-basis property without
   building a `HilbertBasis` on the subtype. A set `{f ∘ Tⁿ}` versus an indexed family: since
   the family is orthonormal it is injective, so the two readings agree.

7. Ergodicity: Mathlib's `Ergodic T μ` (measure preserving and every a.e.-invariant null-
   measurable set is a.e. empty or a.e. everything). "Consequently" is read as: for every `T`,
   `f` with the theorem's properties, `T` is ergodic; same for the unitary equivalence. A
   combined existential `reading_main_full` is also given.

8. Unitary equivalence. `L²(S¹, m)` is realized as `Lp ℂ 2` of `UnitAddCircle` with its
   normalized Haar measure, the circle being parametrized by `t ↦ exp(2πit)` (Mathlib's
   `AddCircle.toCircle`), and the coordinate `w` is `t ↦ exp(2πit)` as a complex number; this is
   the pushforward picture of `(S¹, m)`, not Mathlib's `Circle` type (which has no measure
   instance I found). The equivalence is a surjective linear isometry `Φ : L20 ≃ₗᵢ[ℂ] L²` (a
   unitary), and conjugation is stated as: whenever `h ∈ L20` is the class of `g ∘ T`
   (`g ∈ L20`), `Φ h = w · Φ g` almost everywhere (pointwise a.e. equality of
   representatives, so no `Lp`-class identification is hidden). That `U_T` maps `L20` into
   itself is not separately asserted: it holds since `T` preserves `μ` (the integral of
   `g ∘ T` equals that of `g`), so for every `g ∈ L20` there is such an `h` and the condition
   is never vacuous.

9. Abstract. "Simple Lebesgue spectrum on the entire mean-zero L² space" is read via the
   introduction's sentence: the Koopman operator restricted to `L²₀` is unitarily equivalent to
   multiplication by `w` on `L²(S¹, m)` (`KoopmanIsMulW`). "Standard volume" is `μ`. The first
   abstract sentence ("we solve the probability-preserving form of Banach's problem") has the
   same content and gets no separate statement.
-/

-- ===== reader B: runs/2026-12-02T1628Z/O/torus/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1628Z/O/torus/C/reading.lean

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
