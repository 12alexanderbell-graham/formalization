import Mathlib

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
