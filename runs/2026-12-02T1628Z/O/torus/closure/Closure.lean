import Readings.torus
import ComparatorChallenges.ThreeTorus

/-!
# Closure, family `torus` (O116), target O, run 2026-12-02T1628Z

Frozen challenge: `OAI.ThreeTorus.simple_lebesgue_spectrum : OAI.ThreeTorus.MainConclusion`
(`ComparatorChallenges/ThreeTorus.lean`). Readings: `Readings.torus` (readers A, B, C).

## Links (every reading theorem is closed; no gap, no open bridge)

Reader A (`Fin 3 → UnitAddCircle`, `volume`, global `C^∞` lifts of `T` and `T.symm`):
* `reading_main`       → `closure_A_reading_main`: frozen theorem (via `unpacked`), with the
  bridges `frozen_mu_eq_volume`, `global_lift`, `mp_symm_of_smooth`/`mp_zpow`.
* `reading_ergodic`    → `closure_A_reading_ergodic`: proved outright for every `T, f` with the
  hypotheses (Bessel + `ergodic_of_fixed`); the frozen theorem is not needed (and could not give
  it: the frozen statement is existential, this reading is universal).
* `reading_unitary`    → `closure_A_reading_unitary`: proved outright (`core_unitary`: Hilbert basis
  from the orbit, sent to the Fourier basis; multiplication by `fourier 1` = shift), transported to
  `volume` on `UnitAddCircle` by `haar_eq_volume`.
* `reading_main_full`  → `closure_A_reading_main_full`: the three above.
* `reading_abstract`   → `closure_A_reading_abstract`: `reading_main` + `reading_unitary`.

Reader B (same torus and measure as A, `f : 𝕋³ → ℝ` a genuine real function, spectral model on
Mathlib's `Circle` for EVERY Haar probability measure `m`):
* `readingMainExistence`      → `closure_B_readingMainExistence`: frozen theorem, `f := re` of the
  frozen generator (a.e. real, pulled back along `T ^ n`).
* `readingErgodic`            → `closure_B_readingErgodic`: proved outright (as for A).
* `readingUnitaryEquivalence` → `closure_B_readingUnitaryEquivalence`: proved outright, with the
  bridge `circle_transfer` (every Haar probability measure on `Circle` is the image of normalized
  Haar measure on `ℝ/ℤ` under `toCircle`, by uniqueness of Haar measure).
* `readingAbstract`           → `closure_B_readingAbstract`: main + unitary.

Reader C (`Fin 3 → AddCircle 1`, product of `haarAddCircle` = the frozen `μ` by `rfl`, Koopman
operator with junk value `0` off measure-preserving maps, completeness in orthogonality form):
* `reading_main_orbit_basis`          → `closure_C_reading_main_orbit_basis`: frozen theorem.
* `reading_consequently_ergodic`      → `closure_C_reading_consequently_ergodic`: proved outright;
  orthonormality of the Koopman orbit forces every `T ^ n` to be measure preserving
  (`C_koopman_mp`: otherwise the junk value `0` has norm `0 ≠ 1`).
* `reading_unitary_equivalence`       → `closure_C_reading_unitary_equivalence`: proved outright,
  `W := Φ` on mean-zero classes and `0` elsewhere.
* `reading_abstract_second_sentence`  → `closure_C_reading_abstract_second_sentence`.

## Bridges proved here (definitions that differ between readers and the frozen file)
* Smoothness. Frozen `Smooth`: LOCAL `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` lifts around every
  point of the cover. Readers: one GLOBAL `ContDiff ℝ ∞` lift (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`,
  `C^∞`, not `ω`; C writes `(⊤ : ℕ∞)`, the same term after coercion) for `T` and for `T.symm`.
  Global ⇒ local is trivial; `global_lift` proves local ⇒ global (lift `T ∘ project`
  coordinatewise through the covering `ℝ → ℝ/ℤ`, Mathlib's
  `IsCoveringMap.existsUnique_continuousMap_lifts`, then the global lift differs from each local
  smooth lift by a locally constant integer). So the frozen smoothness is exactly the readers'.
* Measure. Frozen `μ = Measure.pi (fun _ => haarAddCircle)`; A, B use `volume` on
  `Fin 3 → UnitAddCircle` (`frozen_mu_eq_volume`, from `AddCircle.volume_eq_smul_haarAddCircle`
  with period `1`); C's `μT` is the frozen `μ` definitionally.
* Mean-zero space and orbit basis: frozen `H₀` (subtype), `Orthonormal` + `Dense` span in `H₀`;
  unpacked (`unpacked_frozen`) into orthonormality in `L²` and "every mean-zero class lies in the
  closure of the span", from which A's closure equality (with `isClosed_meanZero`) and C's
  orthogonality form (`orth_of_closure`) follow. `Tⁿ` is `zpow` in `Equiv.Perm` everywhere
  (negative powers included).

## Findings
* The frozen statement is not weaker than the text as the readers read it: `T` is a bijection
  smooth with smooth inverse, preserving the normalized product Haar measure; the generator is in
  the complex mean-zero space and real a.e.; the bilateral orbit is orthonormal and densely spans
  the whole complex mean-zero `L²`; ergodicity and the unitary model with `fourier 1 = exp(2πit)`
  on `L²(ℝ/ℤ, normalized Haar)` are included. (Its ergodicity and `W` clauses are not even needed
  here: both consequences are proved from the orbit-basis clause for every such `T`.)
* Reader B's instance `IsProbabilityMeasure (volume : Measure UnitAddCircle)` does not clash:
  neither this repository's Mathlib nor OpenAI's pin has an instance for it (checked with
  `#synth`), and readers A and C declare no instance for it. It is used (as a proved instance) by
  the reader-A/B ergodicity closures (`IsProbabilityMeasure` of the product `volume`).
* Mathlib changed `PreErgodic` between OpenAI's pin (strictly invariant measurable sets) and this
  repository (null-measurable, a.e.-invariant sets); `ergodic_of_fixed` handles both.
-/

namespace TorusClosure

open MeasureTheory Filter Topology

section Mul

/-- Normalized Haar measure on `ℝ/ℤ`. -/
local notation "m₀" => (AddCircle.haarAddCircle (T := (1 : ℝ)))

theorem norm_fourier_one_mul (t : AddCircle (1 : ℝ)) (z : ℂ) : ‖fourier 1 t * z‖ = ‖z‖ := by
  rw [norm_mul, fourier_one, Circle.norm_coe, one_mul]

theorem memLp_mulFourier (x : Lp ℂ 2 m₀) :
    MemLp (fun t => fourier 1 t * (x : AddCircle (1 : ℝ) → ℂ) t) 2 m₀ :=
  (Lp.memLp x).congr_norm
    ((fourier 1).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    (Eventually.of_forall fun t => (norm_fourier_one_mul t _).symm)

/-- Multiplication by the coordinate `w = fourier 1` on `L²(ℝ/ℤ)`, a linear isometry. -/
noncomputable def mulFourierOne : Lp ℂ 2 m₀ →ₗᵢ[ℂ] Lp ℂ 2 m₀ where
  toFun x := (memLp_mulFourier x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mulFourier (x + y)), Lp.coeFn_add x y,
      Lp.coeFn_add ((memLp_mulFourier x).toLp _) ((memLp_mulFourier y).toLp _),
      MemLp.coeFn_toLp (memLp_mulFourier x), MemLp.coeFn_toLp (memLp_mulFourier y)]
      with t h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mulFourier (c • x)), Lp.coeFn_smul c x,
      Lp.coeFn_smul c ((memLp_mulFourier x).toLp _), MemLp.coeFn_toLp (memLp_mulFourier x)]
      with t h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' x := by
    show ‖(memLp_mulFourier x).toLp _‖ = ‖x‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((fourier 1).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
      (Lp.aestronglyMeasurable x) (Eventually.of_forall fun t => norm_fourier_one_mul t _)

theorem coeFn_mulFourierOne (x : Lp ℂ 2 m₀) :
    (mulFourierOne x : AddCircle (1 : ℝ) → ℂ) =ᵐ[m₀] fun t => fourier 1 t * x t :=
  MemLp.coeFn_toLp (memLp_mulFourier x)

theorem mulFourierOne_fourierLp (n : ℤ) : mulFourierOne (fourierLp 2 n) = fourierLp 2 (n + 1) := by
  apply Lp.ext
  filter_upwards [coeFn_mulFourierOne (fourierLp 2 n), coeFn_fourierLp (T := (1 : ℝ)) 2 n,
    coeFn_fourierLp (T := (1 : ℝ)) 2 (n + 1)] with t h1 h2 h3
  rw [h1, h2, h3, add_comm n 1, fourier_add]

end Mul

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An orthonormal bilateral orbit `e (n+1) = U (e n)` that is complete in `K`: no nonzero
`U`-fixed vector of `K` (Bessel: the coefficients of a fixed vector are constant in `n`). -/
theorem core_fixed (K : Submodule ℂ E) (U : E →ₗᵢ[ℂ] E) (e : ℤ → E) (he : Orthonormal ℂ e)
    (hshift : ∀ n, U (e n) = e (n + 1))
    (hcomp : ∀ g ∈ K, (∀ n, inner ℂ (e n) g = 0) → g = 0)
    (g : E) (hg : g ∈ K) (hUg : U g = g) : g = 0 := by
  apply hcomp g hg
  have step : ∀ n : ℤ, inner ℂ (e (n + 1)) g = inner ℂ (e n) g := fun n => by
    rw [← hshift n]
    conv_lhs => rw [← hUg]
    exact U.inner_map_map _ _
  have hconst : ∀ n : ℤ, inner ℂ (e n) g = inner ℂ (e 0) g := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [step, ih]
    | pred k ih =>
      rw [← ih, ← step]
      congr 2
      ring
  have hs := he.inner_products_summable g
  simp_rw [hconst] at hs
  have h0 := (summable_const_iff _).1 hs
  intro n
  rw [hconst n]
  simpa using h0

/-- The unitary model: an orthonormal bilateral orbit complete in a closed `U`-invariant
subspace `K` yields `Φ : K ≃ₗᵢ L²(ℝ/ℤ)` sending `e n` to the `n`-th Fourier character,
which conjugates `U|K` to multiplication by `fourier 1`. -/
theorem core_unitary [CompleteSpace E] (K : Submodule ℂ E) (hKc : IsClosed (K : Set E)) (U : E →ₗᵢ[ℂ] E)
    (hUK : ∀ g ∈ K, U g ∈ K) (e : ℤ → E) (he : Orthonormal ℂ e) (heK : ∀ n, e n ∈ K)
    (hshift : ∀ n, U (e n) = e (n + 1))
    (hcomp : ∀ g ∈ K, (∀ n, inner ℂ (e n) g = 0) → g = 0) :
    ∃ Φ : K ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))),
      ∀ g h : K, (h : E) = U g →
        ((Φ h : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) : AddCircle (1 : ℝ) → ℂ)
          =ᵐ[AddCircle.haarAddCircle] fun t => fourier 1 t * (Φ g : AddCircle (1 : ℝ) → ℂ) t := by
  have : CompleteSpace K := hKc.completeSpace_coe
  set e' : ℤ → K := Set.codRestrict e (K : Set E) heK with he'_def
  have he' : Orthonormal ℂ e' := he.codRestrict K heK
  have hsp : (Submodule.span ℂ (Set.range e'))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have : (x : E) = 0 := by
      apply hcomp x x.2
      intro n
      have := hx (e' n) (Submodule.subset_span ⟨n, rfl⟩)
      exact this
    exact Subtype.ext this
  let b := HilbertBasis.mkOfOrthogonalEqBot he' hsp
  have hb : ⇑b = e' := HilbertBasis.coe_mkOfOrthogonalEqBot he' hsp
  let Φ : K ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    b.repr.trans (fourierBasis (T := (1 : ℝ))).repr.symm
  have hΦ : ∀ n, Φ (e' n) = fourierLp 2 n := by
    intro n
    classical
    have h1 : b.repr (e' n) = lp.single 2 n 1 := by rw [← hb]; exact b.repr_self n
    simp only [Φ, LinearIsometryEquiv.trans_apply, h1]
    rw [HilbertBasis.repr_symm_single, coe_fourierBasis]
  -- multiplication by `fourier 1` on `L²(ℝ/ℤ)`
  let U₀ : K →L[ℂ] K :=
    (U.toContinuousLinearMap.comp K.subtypeL).codRestrict K (fun x => hUK x x.2)
  let A₁ : K →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    (Φ.toContinuousLinearEquiv : K →L[ℂ] _).comp U₀
  let A₂ : K →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    mulFourierOne.toContinuousLinearMap.comp (Φ.toContinuousLinearEquiv : K →L[ℂ] _)
  have hdense : Dense (Submodule.span ℂ (Set.range e') : Set K) := by
    have := b.dense_span
    rw [hb] at this
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 this
  have hA : A₁ = A₂ := by
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨n, rfl⟩
    have hU : U₀ (e' n) = e' (n + 1) := Subtype.ext (hshift n)
    show Φ (U₀ (e' n)) = mulFourierOne (Φ (e' n))
    rw [hU, hΦ, hΦ, mulFourierOne_fourierLp]
  refine ⟨Φ, fun g h hgh => ?_⟩
  have hh : h = U₀ g := Subtype.ext hgh
  have : Φ h = mulFourierOne (Φ g) := by
    rw [hh]
    exact congrArg (fun A : K →L[ℂ] _ => A g) hA
  rw [this]
  exact coeFn_mulFourierOne _

end Core
section LpUtil

variable {X : Type*} [MeasurableSpace X]

/-- The mean-zero subspace of `L²(μ)` (generic in `μ`). -/
noncomputable def mz (μ : Measure X) [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | ∫ x, (g : X → ℂ) x ∂μ = 0}
  zero_mem' := by
    show ∫ x, ((0 : Lp ℂ 2 μ) : X → ℂ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ)]
    simp
  add_mem' := by
    intro f g hf hg
    change ∫ x, (f : X → ℂ) x ∂μ = 0 at hf
    change ∫ x, (g : X → ℂ) x ∂μ = 0 at hg
    change ∫ x, ((f + g : Lp ℂ 2 μ) : X → ℂ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_add f g), Pi.add_def,
      integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two),
      hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    change ∫ x, (f : X → ℂ) x ∂μ = 0 at hf
    change ∫ x, ((c • f : Lp ℂ 2 μ) : X → ℂ) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_smul c f), Pi.smul_def]
    simp only [smul_eq_mul]
    rw [integral_const_mul, hf, mul_zero]

theorem integral_eq_inner_one (μ : Measure X) [IsFiniteMeasure μ] (g : Lp ℂ 2 μ) :
    ∫ x, (g : X → ℂ) x ∂μ = inner ℂ (Lp.const 2 μ (1 : ℂ)) g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
  rw [hx]
  simp

theorem isClosed_meanZero (μ : Measure X) [IsFiniteMeasure μ] :
    IsClosed {g : Lp ℂ 2 μ | ∫ x, (g : X → ℂ) x ∂μ = 0} := by
  simp_rw [integral_eq_inner_one]
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem compMP_congr {μ : Measure X} (f : Lp ℂ 2 μ) {S R : X → X} (hS : MeasurePreserving S μ μ)
    (hR : MeasurePreserving R μ μ) (h : S = R) :
    Lp.compMeasurePreserving S hS f = Lp.compMeasurePreserving R hR f := by
  subst h; rfl

/-- `f ∘ T^(n+1) = (f ∘ T^n) ∘ T` in `L²`. -/
theorem compMP_zpow_succ {μ : Measure X} (T : Equiv.Perm X) (hT : MeasurePreserving T μ μ)
    (n : ℤ) (h1 : MeasurePreserving (⇑(T ^ (n + 1))) μ μ) (h2 : MeasurePreserving (⇑(T ^ n)) μ μ)
    (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (⇑(T ^ (n + 1))) h1 f =
      Lp.compMeasurePreserving T hT (Lp.compMeasurePreserving (⇑(T ^ n)) h2 f) := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply compMP_congr
  rw [zpow_add_one, Equiv.Perm.coe_mul]

theorem integral_compMP {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    (g : Lp ℂ 2 μ) :
    ∫ x, (Lp.compMeasurePreserving T hT g : X → ℂ) x ∂μ = ∫ x, (g : X → ℂ) x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_compMeasurePreserving g hT)]
  change ∫ x, (g : X → ℂ) (T x) ∂μ = _
  have hg : AEStronglyMeasurable (g : X → ℂ) (Measure.map T μ) := by
    rw [hT.map_eq]; exact Lp.aestronglyMeasurable g
  calc ∫ x, (g : X → ℂ) (T x) ∂μ = ∫ y, (g : X → ℂ) y ∂(Measure.map T μ) :=
        (integral_map hT.measurable.aemeasurable hg).symm
    _ = ∫ y, (g : X → ℂ) y ∂μ := by rw [hT.map_eq]

/-- Invariant vectors force ergodicity: if no nonzero mean-zero `L²` class is fixed by the
Koopman operator, `T` is ergodic. -/
theorem ergodic_of_fixed {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ)
    (hfix : ∀ g : Lp ℂ 2 μ, ∫ x, (g : X → ℂ) x ∂μ = 0 →
      Lp.compMeasurePreserving T hT g = g → g = 0) :
    Ergodic T μ := by
  have key : ∀ ⦃s : Set X⦄, MeasurableSet s → T ⁻¹' s = s → EventuallyEmptyOrUniv s (ae μ) := by
    intro s hs hinv
    set c : ℂ := (μ.real s : ℂ) with hc_def
    set g : Lp ℂ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) - Lp.const 2 μ c
      with hg_def
    have hgi : ∫ x, (g : X → ℂ) x ∂μ = 0 := by
      rw [integral_congr_ae (Lp.coeFn_sub _ _), Pi.sub_def,
        integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        integral_indicatorConstLp, integral_congr_ae (Lp.coeFn_const 2 μ c)]
      simp [c]
    have hgT : Lp.compMeasurePreserving T hT g = g := by
      have h1 : Lp.compMeasurePreserving T hT (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ))
          = indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) := by
        rw [Lp.indicatorConstLp_compMeasurePreserving]
        have : ∀ (t : Set X) (ht : MeasurableSet t) (hμt : μ t ≠ ⊤), t = s →
            indicatorConstLp 2 ht hμt (1 : ℂ) = indicatorConstLp 2 hs (measure_ne_top μ s) 1 := by
          rintro t ht hμt rfl; rfl
        exact this _ _ _ hinv
      have h2 : Lp.compMeasurePreserving T hT (Lp.const 2 μ c) = Lp.const 2 μ c := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.const 2 μ c) hT,
          hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ c), Lp.coeFn_const 2 μ c]
          with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]
        rfl
      rw [hg_def, map_sub, h1, h2]
    have h0 := hfix g hgi hgT
    rw [hg_def, sub_eq_zero] at h0
    have hae : ∀ᵐ x ∂μ, s.indicator (fun _ => (1 : ℂ)) x = c := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top μ s)
        (c := (1 : ℂ)), Lp.coeFn_const 2 μ c] with x h1 h2
      rw [h0] at h1
      rw [← h1, h2]
      rfl
    classical
    rw [eventuallyEmptyOrUniv_iff]
    by_cases hc1 : c = 1
    · left
      filter_upwards [hae] with x hx
      by_contra hxs
      have h0 : s.indicator (fun _ => (1 : ℂ)) x = 0 := by simp [hxs]
      rw [h0] at hx
      exact zero_ne_one (hx.trans hc1)
    · right
      filter_upwards [hae] with x hx hxs
      have h1 : s.indicator (fun _ => (1 : ℂ)) x = 1 := by simp [hxs]
      rw [h1] at hx
      exact hc1 hx.symm
  first
    | exact Ergodic.of_preimage_eq hT key
    | exact ⟨hT, ⟨key⟩⟩

/-- Measure-preservation of all integer powers of a permutation from that of `T` and `T⁻¹`. -/
theorem mp_zpow {μ : Measure X} (T : Equiv.Perm X) (h1 : MeasurePreserving T μ μ)
    (h2 : MeasurePreserving T.symm μ μ) : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) μ μ := by
  intro n
  induction n using Int.induction_on with
  | zero => simpa using MeasurePreserving.id μ
  | succ k ih =>
    have : ⇑(T ^ ((k : ℤ) + 1)) = ⇑(T ^ (k : ℤ)) ∘ ⇑T := by rw [zpow_add_one, Equiv.Perm.coe_mul]
    rw [this]; exact ih.comp h1
  | pred k ih =>
    have : ⇑(T ^ (-(k : ℤ) - 1)) = ⇑(T ^ (-(k : ℤ))) ∘ ⇑T.symm := by
      rw [zpow_sub_one, Equiv.Perm.coe_mul]; rfl
    rw [this]; exact ih.comp h2

/-- Completeness in closure form gives completeness in orthogonality form. -/
theorem orth_of_closure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : ℤ → E)
    (g : E) (hg : g ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (h : ∀ n, inner ℂ (e n) g = 0) : g = 0 := by
  have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤ (ℂ ∙ g)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_eq_zero_symm.1 (h n)
  have := hle hg
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  exact inner_self_eq_zero.1 this

end LpUtil

section Lift

open OAI.ThreeTorus

theorem continuous_project : Continuous project :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem isQuotientMap_project : Topology.IsQuotientMap project :=
  IsOpenMap.isQuotientMap
    (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective))
    continuous_project
    (fun y => ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose,
      funext fun i => (QuotientAddGroup.mk_surjective (y i)).choose_spec⟩)

/-- **Bridge (local to global lifts).** A map of `𝕋³` with local `C^∞` lifts on the cover
(the frozen `Smooth`) has a global `C^∞` lift `ℝ³ → ℝ³`: lift `S ∘ project` through the covering
`ℝ → ℝ/ℤ` coordinatewise (`ℝ³` simply connected), then the global lift differs from each local
`C^∞` lift by a locally constant integer vector. -/
theorem global_lift (S : Torus → Torus) (hS : Smooth S) :
    ∃ F : Cover → Cover, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      ∀ x, S (project x) = project (F x) := by
  have hcont : Continuous (fun x => S (project x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, hxU, F, hF, hFU⟩ := hS x
    have hev : (fun y => project (F y)) =ᶠ[𝓝 x] fun y => S (project y) :=
      eventually_of_mem (hU.mem_nhds hxU) fun y hy => (hFU y hy).symm
    exact (continuous_project.continuousAt.comp
      (hF.continuousOn.continuousAt (hU.mem_nhds hxU))).congr hev
  have hcov : IsCoveringMap (QuotientAddGroup.mk : ℝ → UnitAddCircle) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hlift : ∀ i : Fin 3, ∃ G : C(Cover, ℝ), ∀ y,
      (QuotientAddGroup.mk (G y) : UnitAddCircle) = S (project y) i := by
    intro i
    let f : C(Cover, UnitAddCircle) := ⟨fun y => S (project y) i, (continuous_apply i).comp hcont⟩
    obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f 0)
    obtain ⟨G, ⟨-, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f 0 e₀ he₀
    exact ⟨G, fun y => congrFun hG y⟩
  choose G hG using hlift
  refine ⟨fun y i => G i y, ?_, fun y => funext fun i => (hG i y).symm⟩
  rw [contDiff_pi]
  intro i
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hxU, F, hF, hFU⟩ := hS x
  have hUx := hU.mem_nhds hxU
  have hint : ∀ y ∈ U, ∃ k : ℤ, G i y - F y i = k := by
    intro y hy
    have h0 : ((G i y - F y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (hG i y).trans (congrFun (hFU y hy) i)
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨k, by rw [← hk, zsmul_one]⟩
  have hdc : ContinuousAt (fun y => G i y - F y i) x :=
    (G i).continuous.continuousAt.sub
      ((continuous_apply i).continuousAt.comp (hF.continuousOn.continuousAt hUx))
  obtain ⟨k₀, hk₀⟩ := hint x hxU
  have hev : ∀ᶠ y in 𝓝 x, G i y = F y i + k₀ := by
    have := hdc.eventually (Metric.ball_mem_nhds (G i x - F x i) one_pos)
    filter_upwards [this, hUx] with y hy hyU
    obtain ⟨k, hk⟩ := hint y hyU
    rw [hk, hk₀, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hy
    have h1 : |k - k₀| < 1 := by exact_mod_cast hy
    have h2 : k = k₀ := by rw [abs_lt] at h1; omega
    rw [h2] at hk
    linarith
  have hFi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => F y i + k₀) x :=
    ((contDiffAt_pi.1 (hF.contDiffAt hUx)) i).add contDiffAt_const
  exact hFi.congr_of_eventuallyEq hev

/-- A torus map with a continuous global lift is continuous. -/
theorem continuous_of_lift (S : Torus → Torus) (F : Cover → Cover) (hF : Continuous F)
    (h : ∀ x, S (project x) = project (F x)) : Continuous S := by
  rw [isQuotientMap_project.continuous_iff]
  have : S ∘ project = project ∘ F := funext h
  rw [this]
  exact continuous_project.comp hF

end Lift
section CircleTransfer

local notation "m₀" => (AddCircle.haarAddCircle (T := (1 : ℝ)))

theorem compMP_congr' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (f : Lp ℂ 2 ν) {S R : X → Y} (hS : MeasurePreserving S μ ν)
    (hR : MeasurePreserving R μ ν) (h : S = R) :
    Lp.compMeasurePreserving S hS f = Lp.compMeasurePreserving R hR f := by
  subst h; rfl

/-- **Bridge (`ℝ/ℤ` to Mathlib's `Circle`).** Every Haar probability measure `m` on `Circle` is
the image of normalized Haar measure on `ℝ/ℤ` under `t ↦ exp(2πit)`, so `L²(ℝ/ℤ) ≃ L²(Circle, m)`
carries multiplication by `fourier 1` to multiplication by the coordinate `z`. -/
theorem circle_transfer (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m] :
    ∃ Ψ : Lp ℂ 2 m₀ ≃ₗᵢ[ℂ] Lp ℂ 2 m, ∀ x y : Lp ℂ 2 m₀,
      (y : AddCircle (1 : ℝ) → ℂ) =ᵐ[m₀] (fun t => fourier 1 t * (x : AddCircle (1 : ℝ) → ℂ) t) →
      (Ψ y : Circle → ℂ) =ᵐ[m] fun z => (z : ℂ) * (Ψ x : Circle → ℂ) z := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he : ∀ t, e t = AddCircle.toCircle t := AddCircle.homeomorphCircle_apply one_ne_zero
  let em : AddCircle (1 : ℝ) ≃ᵐ Circle := e.toMeasurableEquiv
  have hem : ∀ t, em t = AddCircle.toCircle t := he
  have hinv : (Measure.map em m₀).IsMulLeftInvariant := by
    constructor
    intro c
    obtain ⟨a, rfl⟩ := em.surjective c
    rw [Measure.map_map (measurable_const_mul _) em.measurable]
    have : (fun z => em a * z) ∘ em = em ∘ (fun t => a + t) := by
      funext t
      simp only [Function.comp, hem, AddCircle.toCircle_add]
    rw [this, ← Measure.map_map em.measurable (measurable_const_add a),
      map_add_left_eq_self]
  have : IsProbabilityMeasure (Measure.map em m₀) := by
    first
      | exact (Measure.isProbabilityMeasure_map_iff em.measurable.aemeasurable).2 inferInstance
      | exact isProbabilityMeasure_map em.measurable.aemeasurable
  have hsm := Measure.isMulLeftInvariant_eq_smul (Measure.map em m₀) m
  have hc : Measure.haarScalarFactor (Measure.map em m₀) m = 1 := by
    have h1 := congrArg (fun ν : Measure Circle => ν Set.univ) hsm
    simp only [measure_univ, Measure.smul_apply] at h1
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  have hmap : Measure.map em m₀ = m := by rw [hsm, hc, one_smul]
  have hmp : MeasurePreserving em m₀ m := ⟨em.measurable, hmap⟩
  have hmp' : MeasurePreserving em.symm m m₀ := hmp.symm em
  let L : Lp ℂ 2 m₀ →ₗᵢ[ℂ] Lp ℂ 2 m := Lp.compMeasurePreservingₗᵢ ℂ em.symm hmp'
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨Lp.compMeasurePreserving em hmp y, ?_⟩
    show Lp.compMeasurePreserving em.symm hmp' (Lp.compMeasurePreserving em hmp y) = y
    rw [← Lp.compMeasurePreserving_comp_apply,
      compMP_congr' y _ (MeasurePreserving.id m) em.self_comp_symm,
      Lp.compMeasurePreserving_id_apply]
  refine ⟨LinearIsometryEquiv.ofSurjective L hsurj, fun x y hxy => ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving y hmp', Lp.coeFn_compMeasurePreserving x hmp',
    hmp'.quasiMeasurePreserving.ae_eq_comp hxy] with z h1 h2 h3
  show (L y : Circle → ℂ) z = (z : ℂ) * (L x : Circle → ℂ) z
  have h1' : (L y : Circle → ℂ) z = (y : AddCircle (1 : ℝ) → ℂ) (em.symm z) := h1
  have h2' : (L x : Circle → ℂ) z = (x : AddCircle (1 : ℝ) → ℂ) (em.symm z) := h2
  rw [h1', h2']
  simp only [Function.comp] at h3
  rw [h3, fourier_one, ← hem, em.apply_symm_apply]

/-- Normalized Haar measure on `ℝ/ℤ` is Mathlib's `volume` on `UnitAddCircle`. -/
theorem haar_eq_volume : (AddCircle.haarAddCircle (T := (1 : ℝ))) =
    (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- Transport of the unitary model to any measure equal to normalized Haar measure, with the
coordinate written as `toCircle`. -/
theorem transfer_circle_measure {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ν : Measure (AddCircle (1 : ℝ))) (hν : AddCircle.haarAddCircle = ν) (P : K → K → Prop)
    (h : ∃ Φ : K ≃ₗᵢ[ℂ] Lp ℂ 2 m₀, ∀ g h, P g h →
      ((Φ h : Lp ℂ 2 m₀) : AddCircle (1 : ℝ) → ℂ) =ᵐ[m₀]
        fun t => fourier 1 t * (Φ g : AddCircle (1 : ℝ) → ℂ) t) :
    ∃ Φ : K ≃ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ g h, P g h →
      ((Φ h : Lp ℂ 2 ν) : AddCircle (1 : ℝ) → ℂ) =ᵐ[ν]
        fun t => (AddCircle.toCircle t : ℂ) * (Φ g : AddCircle (1 : ℝ) → ℂ) t := by
  subst hν
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ, fun g h hP => (hΦ g h hP).mono fun t ht => by simp only [ht, fourier_one]⟩

end CircleTransfer
section Frozen

open OAI.ThreeTorus

/-- The frozen data (map, generator, orbit basis), re-expressed over a measure `ν` on the torus
(so that it can be transported to a measure equal to the frozen `μ`). -/
def Unpacked (ν : Measure Torus) : Prop :=
  ∃ T : Equiv.Perm Torus, Smooth T ∧ Smooth T.symm ∧ MeasurePreserving T ν ν ∧
    ∃ f : Lp ℂ 2 ν, (∫ x, (f : Torus → ℂ) x ∂ν = 0) ∧ (∀ᵐ x ∂ν, ((f : Torus → ℂ) x).im = 0) ∧
      ∃ e : ℤ → Lp ℂ 2 ν, (∀ n, (e n : Torus → ℂ) =ᵐ[ν] fun x => (f : Torus → ℂ) ((T ^ n) x)) ∧
        (∀ n, ∫ x, (e n : Torus → ℂ) x ∂ν = 0) ∧ Orthonormal ℂ e ∧
        ∀ g : Lp ℂ 2 ν, ∫ x, (g : Torus → ℂ) x ∂ν = 0 →
          g ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure

/-- Unpacking `OAI.ThreeTorus.simple_lebesgue_spectrum`. -/
theorem unpacked_frozen : Unpacked μ := by
  obtain ⟨T, hS, hS', hmp, f, hreal, v, hv, horth, hdense, -, -⟩ := simple_lebesgue_spectrum
  refine ⟨T, hS, hS', hmp, f.1, f.2, hreal, fun n => (v n).1, hv, fun n => (v n).2,
    Orthonormal.comp_linearIsometry (v := v) horth meanZero.subtypeₗᵢ, ?_⟩
  intro g hg
  have hmem : (⟨g, hg⟩ : H₀) ∈ closure (Submodule.span ℂ (Set.range v) : Set H₀) := hdense _
  have hle : Submodule.span ℂ (Set.range v) ≤
      (Submodule.span ℂ (Set.range fun n => (v n : H))).comap meanZero.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n, rfl⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact map_mem_closure continuous_subtype_val hmem fun x hx => hle hx

theorem unpacked (ν : Measure Torus) (h : μ = ν) : Unpacked ν := by
  subst h
  exact unpacked_frozen

/-- The frozen measure (product of normalized Haar measures) is `volume` on `Fin 3 → UnitAddCircle`. -/
theorem frozen_mu_eq_volume : μ = (volume : Measure Torus) := by
  unfold μ
  rw [volume_pi]
  congr 1
  funext i
  exact haar_eq_volume

/-- Inverse of a smooth (frozen sense) map is measure preserving. -/
theorem mp_symm_of_smooth {ν : Measure Torus} (T : Equiv.Perm Torus)
    (hmp : MeasurePreserving T ν ν) (hS' : Smooth T.symm) : MeasurePreserving T.symm ν ν := by
  obtain ⟨G, hG, hGl⟩ := global_lift T.symm hS'
  have hTm : Measurable T.symm := (continuous_of_lift _ G hG.continuous hGl).measurable
  let eT : Torus ≃ᵐ Torus := ⟨T, hmp.measurable, hTm⟩
  exact hmp.symm eT

end Frozen

/-! ## Reader A -/

theorem closure_A_reading_main : type_of% @ReaderA.reading_main := by
  obtain ⟨T, hS, hS', hmp, f, hf0, hreal, e, he, he0, horth, hcl⟩ :=
    unpacked _ frozen_mu_eq_volume
  have hTn := mp_zpow T hmp (mp_symm_of_smooth T hmp hS')
  obtain ⟨F, hF, hFl⟩ := global_lift T hS
  obtain ⟨G, hG, hGl⟩ := global_lift T.symm hS'
  refine ⟨T, hmp, hTn, f, ⟨F, G, hF, hG, hFl, hGl⟩, hf0, hreal, ?_⟩
  have horb : ReaderA.orbit T hTn f = e :=
    funext fun n => Lp.ext ((Lp.coeFn_compMeasurePreserving f (hTn n)).trans (he n).symm)
  rw [ReaderA.OrbitIsONBofL20, horb]
  refine ⟨horth, le_antisymm ?_ fun g hg => hcl g hg⟩
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_meanZero _)
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact he0 n

theorem A_shift (T : Equiv.Perm ReaderA.Torus3) (hT : MeasurePreserving (⇑T) ReaderA.μ ReaderA.μ)
    (hTn : ∀ n : ℤ, MeasurePreserving (⇑(T ^ n)) ReaderA.μ ReaderA.μ) (f : Lp ℂ 2 ReaderA.μ)
    (n : ℤ) : Lp.compMeasurePreservingₗᵢ ℂ T hT (ReaderA.orbit T hTn f n) =
      ReaderA.orbit T hTn f (n + 1) :=
  (compMP_zpow_succ T hT n (hTn (n + 1)) (hTn n) f).symm

theorem closure_A_reading_ergodic : type_of% @ReaderA.reading_ergodic := by
  intro T hT hTn f _ _ _ honb
  apply ergodic_of_fixed hT
  intro g hg hgT
  exact core_fixed ReaderA.L20 (Lp.compMeasurePreservingₗᵢ ℂ T hT) _ honb.1 (A_shift T hT hTn f)
    (fun g hg hperp => orth_of_closure _ g (by rw [honb.2]; exact hg) hperp) g hg hgT

theorem closure_A_reading_unitary : type_of% @ReaderA.reading_unitary := by
  intro T hT hTn f _ _ _ honb
  have hUK : ∀ g ∈ ReaderA.L20, Lp.compMeasurePreservingₗᵢ ℂ T hT g ∈ ReaderA.L20 :=
    fun g hg => (integral_compMP hT g).trans hg
  have hcore := core_unitary ReaderA.L20 (isClosed_meanZero _) (Lp.compMeasurePreservingₗᵢ ℂ T hT)
    hUK (ReaderA.orbit T hTn f) honb.1
    (fun n => by
      rw [← honb.2]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    (A_shift T hT hTn f)
    (fun g hg hperp => orth_of_closure _ g (by rw [honb.2]; exact hg) hperp)
  exact transfer_circle_measure _ haar_eq_volume _ hcore

theorem closure_A_reading_main_full : type_of% @ReaderA.reading_main_full := by
  obtain ⟨T, hT, hTn, f, hs, hf, hr, honb⟩ := closure_A_reading_main
  exact ⟨T, hT, hTn, f, hs, hf, hr, honb, closure_A_reading_ergodic T hT hTn f hs hf hr honb,
    closure_A_reading_unitary T hT hTn f hs hf hr honb⟩

theorem closure_A_reading_abstract : type_of% @ReaderA.reading_abstract := by
  obtain ⟨T, hT, hTn, f, hs, hf, hr, honb⟩ := closure_A_reading_main
  exact ⟨T, hT, hs, closure_A_reading_unitary T hT hTn f hs hf hr honb⟩
/-! ## Reader B -/

theorem closure_B_readingMainExistence : type_of% @ReaderB.readingMainExistence := by
  obtain ⟨T, hS, hS', hmp, f, hf0, hreal, e, he, he0, horth, hcl⟩ :=
    unpacked ReaderB.μ frozen_mu_eq_volume
  have hTn := mp_zpow T hmp (mp_symm_of_smooth T hmp hS')
  refine ⟨T, ⟨global_lift T hS, global_lift T.symm hS'⟩, hmp,
    fun x => ((f : ReaderB.Torus3 → ℂ) x).re, e, fun n => ?_, he0, horth, hcl⟩
  filter_upwards [he n, (hTn n).quasiMeasurePreserving.ae hreal] with x h1 h2
  rw [h1]
  exact Complex.ext (by simp) (by simp [h2])

theorem B_shift (T : Equiv.Perm ReaderB.Torus3) (hT : MeasurePreserving T ReaderB.μ ReaderB.μ)
    (f : ReaderB.Torus3 → ℝ) (e : ℤ → Lp ℂ 2 ReaderB.μ)
    (hrep : ∀ n : ℤ, e n =ᵐ[ReaderB.μ] fun x => ((f ((T ^ n) x) : ℝ) : ℂ)) (n : ℤ) :
    Lp.compMeasurePreservingₗᵢ ℂ T hT (e n) = e (n + 1) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (e n) hT,
    hT.quasiMeasurePreserving.ae_eq_comp (hrep n), hrep (n + 1)] with x h1 h2 h3
  have h1' : (Lp.compMeasurePreservingₗᵢ ℂ T hT (e n) : ReaderB.Torus3 → ℂ) x = (e n) (T x) := h1
  rw [h1', h3]
  have h2' : (e n) (T x) = ((f ((T ^ n) (T x)) : ℝ) : ℂ) := h2
  rw [h2', zpow_add_one, Equiv.Perm.mul_apply]

theorem closure_B_readingErgodic : type_of% @ReaderB.readingErgodic := by
  intro T hT f e h
  obtain ⟨hrep, -, horth, hcl⟩ := h
  apply ergodic_of_fixed hT
  intro g hg hgT
  exact core_fixed (mz ReaderB.μ) (Lp.compMeasurePreservingₗᵢ ℂ T hT) e horth
    (B_shift T hT f e hrep) (fun g hg hp => orth_of_closure e g (hcl g hg) hp) g hg hgT

theorem closure_B_readingUnitaryEquivalence : type_of% @ReaderB.readingUnitaryEquivalence := by
  intro T hT f e h m _ _
  obtain ⟨hrep, hmz, horth, hcl⟩ := h
  have hUK : ∀ g ∈ ReaderB.L20, Lp.compMeasurePreservingₗᵢ ℂ T hT g ∈ ReaderB.L20 :=
    fun g hg => (integral_compMP hT g).trans hg
  obtain ⟨Φ, hΦ⟩ := core_unitary ReaderB.L20 (isClosed_meanZero _)
    (Lp.compMeasurePreservingₗᵢ ℂ T hT) hUK e horth hmz (B_shift T hT f e hrep)
    (fun g hg hp => orth_of_closure e g (hcl g hg) hp)
  obtain ⟨Ψ, hΨ⟩ := circle_transfer m
  refine ⟨Φ.trans Ψ, fun g => ⟨⟨Lp.compMeasurePreservingₗᵢ ℂ T hT g, hUK g g.2⟩, rfl, ?_⟩⟩
  exact hΨ (Φ g) _ (hΦ g _ rfl)

theorem closure_B_readingAbstract : type_of% @ReaderB.readingAbstract := by
  obtain ⟨T, hs, hT, f, e, h⟩ := closure_B_readingMainExistence
  exact ⟨T, hT, hs, closure_B_readingUnitaryEquivalence T hT f e h⟩

/-! ## Reader C -/

/-- `ReaderC.μT` is a probability measure (it is the frozen `μ`, by `rfl`). -/
instance C_prob : IsProbabilityMeasure ReaderC.μT := by
  unfold ReaderC.μT; infer_instance

theorem C_koopman_mp (T : Equiv.Perm ReaderC.Torus) (f : Lp ℂ 2 ReaderC.μT)
    (h : Orthonormal ℂ (fun n : ℤ => ReaderC.koopman ⇑(T ^ n) f)) (n : ℤ) :
    MeasurePreserving (⇑(T ^ n)) ReaderC.μT ReaderC.μT := by
  by_contra hn
  have h1 := h.1 n
  simp only [ReaderC.koopman, dif_neg hn, norm_zero] at h1
  exact zero_ne_one h1

theorem C_koopman_eq (S : ReaderC.Torus → ReaderC.Torus) (hS : MeasurePreserving S ReaderC.μT ReaderC.μT)
    (g : Lp ℂ 2 ReaderC.μT) : ReaderC.koopman S g = Lp.compMeasurePreserving S hS g := by
  simp only [ReaderC.koopman, dif_pos hS]

theorem closure_C_reading_main_orbit_basis : type_of% @ReaderC.reading_main_orbit_basis := by
  obtain ⟨T, hS, hS', hmp, f, hf0, hreal, e, he, he0, horth, hcl⟩ := unpacked ReaderC.μT rfl
  have hTn := mp_zpow T hmp (mp_symm_of_smooth T hmp hS')
  obtain ⟨F, hF, hFl⟩ := global_lift T hS
  obtain ⟨G, hG, hGl⟩ := global_lift T.symm hS'
  have hk : (fun n : ℤ => ReaderC.koopman ⇑(T ^ n) f) = e := funext fun n => by
    rw [C_koopman_eq _ (hTn n)]
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (hTn n)).trans (he n).symm)
  refine ⟨T, f, ⟨F, G, hF, hG, hFl, hGl⟩, hmp, hreal, hf0, ?_⟩
  rw [ReaderC.IsOrbitBasisOfMeanZero, hk]
  exact ⟨horth, fun g hg hp => orth_of_closure e g (hcl g hg)
    (fun n => by rw [← congrFun hk n]; exact hp n)⟩

theorem C_shift (T : Equiv.Perm ReaderC.Torus) (hMP : MeasurePreserving ⇑T ReaderC.μT ReaderC.μT)
    (f : Lp ℂ 2 ReaderC.μT) (h : Orthonormal ℂ (fun n : ℤ => ReaderC.koopman ⇑(T ^ n) f))
    (n : ℤ) : Lp.compMeasurePreservingₗᵢ ℂ T hMP (ReaderC.koopman ⇑(T ^ n) f) =
      ReaderC.koopman ⇑(T ^ (n + 1)) f := by
  rw [C_koopman_eq _ (C_koopman_mp T f h n), C_koopman_eq _ (C_koopman_mp T f h (n + 1)),
    compMP_zpow_succ T hMP n]
  rfl

theorem closure_C_reading_consequently_ergodic : type_of% @ReaderC.reading_consequently_ergodic := by
  intro T f _ hMP _ _ hONB
  apply ergodic_of_fixed hMP
  intro g hg hgT
  exact core_fixed (mz ReaderC.μT) (Lp.compMeasurePreservingₗᵢ ℂ T hMP) _ hONB.1
    (C_shift T hMP f hONB.1) hONB.2 g hg hgT

theorem closure_C_reading_unitary_equivalence : type_of% @ReaderC.reading_unitary_equivalence := by
  intro T f _ hMP _ hmz hONB
  have hUK : ∀ g ∈ mz ReaderC.μT, Lp.compMeasurePreservingₗᵢ ℂ T hMP g ∈ mz ReaderC.μT :=
    fun g hg => (integral_compMP hMP g).trans hg
  have hmzK : ∀ n : ℤ, ReaderC.koopman ⇑(T ^ n) f ∈ mz ReaderC.μT := fun n => by
    rw [C_koopman_eq _ (C_koopman_mp T f hONB.1 n)]
    exact (integral_compMP _ f).trans hmz
  obtain ⟨Φ, hΦ⟩ := transfer_circle_measure ReaderC.mS1 rfl _ <|
    core_unitary (mz ReaderC.μT) (isClosed_meanZero _)
      (Lp.compMeasurePreservingₗᵢ ℂ T hMP) hUK _ hONB.1 hmzK (C_shift T hMP f hONB.1) hONB.2
  classical
  let W : Lp ℂ 2 ReaderC.μT → Lp ℂ 2 ReaderC.mS1 := fun g =>
    if hg : g ∈ mz ReaderC.μT then Φ ⟨g, hg⟩ else 0
  have hW : ∀ g (hg : g ∈ mz ReaderC.μT), W g = Φ ⟨g, hg⟩ := fun g hg => dif_pos hg
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro g h hg hh a b
    have hg' : g ∈ mz ReaderC.μT := hg
    have hh' : h ∈ mz ReaderC.μT := hh
    have hab : a • g + b • h ∈ mz ReaderC.μT :=
      (mz ReaderC.μT).add_mem ((mz ReaderC.μT).smul_mem a hg') ((mz ReaderC.μT).smul_mem b hh')
    rw [hW _ hab, hW _ hg', hW _ hh']
    have : (⟨a • g + b • h, hab⟩ : mz ReaderC.μT) = a • ⟨g, hg'⟩ + b • ⟨h, hh'⟩ := rfl
    rw [this, map_add, map_smul, map_smul]
  · intro g hg
    have hg' : g ∈ mz ReaderC.μT := hg
    rw [hW _ hg', LinearIsometryEquiv.norm_map]
    rfl
  · intro k
    refine ⟨(Φ.symm k : Lp ℂ 2 ReaderC.μT), (Φ.symm k).2, ?_⟩
    rw [hW _ (Φ.symm k).2]
    exact Φ.apply_symm_apply k
  · intro g hg
    have hg' : g ∈ mz ReaderC.μT := hg
    have hUg : ReaderC.koopman ⇑T g ∈ mz ReaderC.μT := by
      rw [C_koopman_eq _ hMP]; exact hUK g hg'
    rw [hW _ hUg, hW _ hg']
    have := hΦ ⟨g, hg'⟩ ⟨ReaderC.koopman ⇑T g, hUg⟩ (C_koopman_eq _ hMP g)
    exact this

theorem closure_C_reading_abstract_second_sentence : type_of% @ReaderC.reading_abstract_second_sentence := by
  obtain ⟨T, f, hs, hMP, hreal, hmz, hONB⟩ := closure_C_reading_main_orbit_basis
  exact ⟨T, hs, hMP, closure_C_reading_unitary_equivalence T f hs hMP hreal hmz hONB⟩

end TorusClosure

#print axioms TorusClosure.closure_A_reading_main_full
#print axioms TorusClosure.closure_A_reading_main
#print axioms TorusClosure.closure_A_reading_ergodic
#print axioms TorusClosure.closure_A_reading_unitary
#print axioms TorusClosure.closure_A_reading_abstract
#print axioms TorusClosure.closure_B_readingMainExistence
#print axioms TorusClosure.closure_B_readingErgodic
#print axioms TorusClosure.closure_B_readingUnitaryEquivalence
#print axioms TorusClosure.closure_B_readingAbstract
#print axioms TorusClosure.closure_C_reading_main_orbit_basis
#print axioms TorusClosure.closure_C_reading_consequently_ergodic
#print axioms TorusClosure.closure_C_reading_unitary_equivalence
#print axioms TorusClosure.closure_C_reading_abstract_second_sentence
#print axioms TorusClosure.global_lift
#print axioms TorusClosure.circle_transfer
