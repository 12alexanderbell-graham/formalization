import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.ATorus
import Closure.AClauseIII

/-!
# W16 `DMass` (run 2026-12-09T1828Z, wave 4): reader A ⇒ frozen′, local mass

From reader A's admissible solution `FA` with datum `F₀`, the descended frozen objects
`Fd t z = FA t (torusRepresentative z.1) z.2` and `f0d z = F₀ (torusRepresentative z.1) z.2`
satisfy the `AdmissibleGlobal` fields `local_mass_integrable` and `local_mass`.

Plan.
1. `Fd_proj`, `f0d_proj`: `Fd t (torusProjection x, v) = FA t x v` (`t ≥ 0`) and
   `f0d (torusProjection x, v) = F₀ x v`, by `repr_proj_eq_add_lat` and periodicity.
2. A frozen `MassTest φ` gives `ψ := psiOf φ`, `ψ (t, y) = φ.toFun t (torusProjection y)`,
   an `AdmissibleTestTX` (`admissible_psiOf`); `φ.transportDerivative t z` is *by definition*
   `fderiv ψ (t, torusRepresentative z.1) (1, z.2)` (`transport_eq`, `rfl`).
3. Bounds: `ψ` and `Dψ` are bounded on `[0,R] × cube` (compactness), and `Dψ = 0` for
   `R < |t|` (`ψ` vanishes on that open set).
4. Moment bound: `∫⁻ ofReal (g w) dμΩ ≤ 2 · massEnergyEntropy g` for `0 ≤ g`,
   `w ≤ 2 (1 + |v|²)`; so `F₀`, `FA t`, `FA t • v` are `μΩ`-integrable (`t ≥ 0`).
5. Joint integrability of `gA ((t,x),v) = FA t x v · Dψ(t,x)(1,v)` on `μST (Ici 0)`:
   `|gA| ≤ 1_{[0,R]}(t) C FA (1 + |v|)` a.e., and Tonelli with the ClauseI bound on `[0,R]`.
6. The frozen bulk integrand pulled back by `(t,(x,v)) ↦ (t, liftA (x,v))` equals `gA` a.e.
   (`x ∈ cube`), so integrability transfers (`integrable_map_measure`) and the integral equals
   `∫ gA d(νA ⊗ dv) = ∫ (ρ ∂_tψ + Dψ(0,j)) dνA` (Fubini, `fiber_split`).
7. Reader A's `LocalMass` for `ψ`; the initial term is `∫_Ω F₀ ψ(0,·)` moved back by `lowerA`.
-/

noncomputable section

namespace ClosureBz.DMass

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.ATorus
open scoped ENNReal

local notation "E" => ReaderBzA.E

/-! ## The descended objects -/

/-- The frozen evolution descended from reader A's `FA`. -/
abbrev Fd (FA : ℝ → E → E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2

/-- The frozen datum descended from reader A's `F₀`. -/
abbrev f0d (F₀ : E → E → ℝ) : Density :=
  fun (z : Phase) => F₀ (torusRepresentative z.1) z.2

example (FA : ℝ → E → E → ℝ) :
    Fd FA = fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2 := rfl
example (F₀ : E → E → ℝ) : f0d F₀ = fun (z : Phase) => F₀ (torusRepresentative z.1) z.2 := rfl

variable {F₀ : E → E → ℝ} {FA : ℝ → E → E → ℝ}

theorem Fd_proj (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) (ht : 0 ≤ t) (x v : E) :
    Fd FA t (torusProjection x, v) = FA t x v := by
  show FA t (torusRepresentative (torusProjection x)) v = FA t x v
  rw [AClauseIII.repr_proj_eq_add_lat]
  exact hAd.2.2.1 t ht v _ x

theorem f0d_proj (hD : ReaderBzA.AdmissibleDatum F₀) (x v : E) :
    f0d F₀ (torusProjection x, v) = F₀ x v := by
  show F₀ (torusRepresentative (torusProjection x)) v = F₀ x v
  rw [AClauseIII.repr_proj_eq_add_lat]
  exact hD.2.2.1 v _ x

/-! ## The test `ψ` of a frozen mass test -/

/-- Reader A's `ψ(t,y)` from a frozen mass test. -/
def psiOf (φ : MassTest) (p : ℝ × E) : ℝ := φ.toFun p.1 (torusProjection p.2)

theorem transport_eq (φ : MassTest) (t : ℝ) (z : Phase) :
    φ.transportDerivative t z = fderiv ℝ (psiOf φ) (t, torusRepresentative z.1) (1, z.2) := rfl

theorem admissible_psiOf (φ : MassTest) : ReaderBzA.AdmissibleTestTX (psiOf φ) := by
  obtain ⟨R, hR0, hR⟩ := φ.compact_time
  refine ⟨φ.regular, fun t k x => ?_, R + 1, fun t x ht => hR t _ ?_⟩
  · simp only [psiOf, torusProjection_add_lat]
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem fderiv_psiOf_eq_zero (φ : MassTest) {R : ℝ}
    (hR : ∀ t x, R < |t| → φ.toFun t x = 0) (p : ℝ × E) (hp : R < |p.1|) :
    fderiv ℝ (psiOf φ) p = 0 := by
  have hev : psiOf φ =ᶠ[nhds p] fun _ => (0 : ℝ) := by
    have hm : {q : ℝ × E | R < |q.1|} ∈ nhds p :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds hp
    filter_upwards [hm] with q hq
    exact hR _ _ hq
  rw [hev.fderiv_eq]
  simp

theorem bound_cube {F' : Type*} [NormedAddCommGroup F'] {g : ℝ × E → F'} (hg : Continuous g)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 R, ∀ x ∈ ReaderBzA.cube, ‖g (t, x)‖ ≤ C := by
  set K : Set E := (WithLp.toLp 2) '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) with hKdef
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp _ _)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x hx => le_trans ?_ (le_max_left _ _)⟩
  exact hC _ ⟨ht, ⟨WithLp.ofLp x, fun i _ => Ico_subset_Icc_self (hx i), rfl⟩⟩

/-! ## Moment bounds -/

theorem lintegral_weight_le {g : E → E → ℝ} (hg0 : ∀ x v, 0 ≤ g x v) {w : E → ℝ}
    (hw : ∀ v, w v ≤ 2 * (1 + ‖v‖ ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (g p.1 p.2 * w p.2) ∂(ReaderBzA.μΩ) ≤
      2 * ReaderBzA.massEnergyEntropy g := by
  unfold ReaderBzA.massEnergyEntropy
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  have h0 := hg0 p.1 p.2
  have hl := abs_nonneg (Real.log (g p.1 p.2))
  have h1 := mul_le_mul_of_nonneg_left (hw p.2) h0
  calc ENNReal.ofReal (g p.1 p.2 * w p.2)
      ≤ ENNReal.ofReal (2 * (g p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (g p.1 p.2)|))) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg h0 hl]
    _ = 2 * ENNReal.ofReal (g p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (g p.1 p.2)|)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

theorem integrable_weight {g : E → E → ℝ} (hgm : Measurable (fun p : E × E => g p.1 p.2))
    (hg0 : ∀ x v, 0 ≤ g x v) (hg : ReaderBzA.massEnergyEntropy g < ⊤) {w : E → ℝ}
    (hwm : Measurable w) (hw0 : ∀ v, 0 ≤ w v) (hw : ∀ v, w v ≤ 2 * (1 + ‖v‖ ^ 2)) :
    Integrable (fun p : E × E => g p.1 p.2 * w p.2) ReaderBzA.μΩ := by
  refine ⟨(hgm.mul (hwm.comp measurable_snd)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => mul_nonneg (hg0 _ _) (hw0 _))]
  exact lt_of_le_of_lt (lintegral_weight_le hg0 hw) (ENNReal.mul_lt_top (by simp) hg)

theorem w_one (v : E) : (1 : ℝ) ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖]
theorem w_norm (v : E) : ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
theorem w_one_add (v : E) : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

theorem measurable_slice (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) :
    Measurable (fun p : E × E => FA t p.1 p.2) :=
  hAd.1.comp (measurable_const.prodMk measurable_id)

theorem mee_lt_top (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) (ht : 0 ≤ t) :
    ReaderBzA.massEnergyEntropy (FA t) < ⊤ := by
  obtain ⟨C, hC, hb⟩ := hAd.2.2.2.1.2.2 t
  exact lt_of_le_of_lt (hb t ⟨ht, le_rfl⟩) hC

theorem integrable_massA (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : E × E => FA t p.1 p.2) ReaderBzA.μΩ := by
  have h := integrable_weight (measurable_slice hAd t) (hAd.2.1 t ht) (mee_lt_top hAd t ht)
    (w := fun _ => 1) measurable_const (fun _ => zero_le_one) w_one
  simpa using h

theorem integrable_momA (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : E × E => FA t p.1 p.2 • p.2) ReaderBzA.μΩ := by
  have h := integrable_weight (measurable_slice hAd t) (hAd.2.1 t ht) (mee_lt_top hAd t ht)
    measurable_norm (fun v => norm_nonneg v) w_norm
  refine h.mono' ((measurable_slice hAd t).smul measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hAd.2.1 t ht _ _)]

/-! ## The reader-side integrands -/

/-- Reader-side integrand on `((t, x), v)`. -/
def gA (FA : ℝ → E → E → ℝ) (ψ : ℝ × E → ℝ) (w : (ℝ × E) × E) : ℝ :=
  FA w.1.1 w.1.2 w.2 * fderiv ℝ ψ w.1 (1, w.2)

/-- Reader A's local-mass bulk integrand. -/
def bulk (FA : ℝ → E → E → ℝ) (ψ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ReaderBzA.rho FA p.1 p.2 * fderiv ℝ ψ p (1, 0) + fderiv ℝ ψ p (0, ReaderBzA.jflux FA p.1 p.2)

theorem measurable_FA3 (hAd : ReaderBzA.Admissible F₀ FA) :
    Measurable (fun w : (ℝ × E) × E => FA w.1.1 w.1.2 w.2) :=
  hAd.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem measurable_gA (hAd : ReaderBzA.Admissible F₀ FA) {ψ : ℝ × E → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) : Measurable (gA FA ψ) := by
  have hm : Measurable (fun w : (ℝ × E) × E => (w.1, ((1 : ℝ), w.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact (measurable_FA3 hAd).mul ((AClauseIII.continuous_dpsi hs).measurable.comp hm)

theorem measurable_bulk (hAd : ReaderBzA.Admissible F₀ FA) {ψ : ℝ × E → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) : Measurable (bulk FA ψ) := by
  have hrho : Measurable (fun a : ℝ × E => ∫ v, FA a.1 a.2 v) :=
    ((measurable_FA3 hAd).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure E))).measurable
  have hj : Measurable (fun a : ℝ × E => ∫ v, FA a.1 a.2 v • v) :=
    (((measurable_FA3 hAd).smul measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure E))).measurable
  have hc := (AClauseIII.continuous_dpsi hs).measurable
  have h1 : Measurable (fun a : ℝ × E => fderiv ℝ ψ a (1, 0)) :=
    hc.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable (fun a : ℝ × E => fderiv ℝ ψ a (0, ∫ v, FA a.1 a.2 v • v)) :=
    hc.comp (measurable_id.prodMk (measurable_const.prodMk hj))
  exact (hrho.mul h1).add h2

theorem bulk_ae_eq (hAd : ReaderBzA.Admissible F₀ FA) {ψ : ℝ × E → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    bulk FA ψ =ᵐ[AClauseIII.νA] fun a => ∫ v, gA FA ψ (a, v) := by
  have hR : Measurable (fun a : ℝ × E => ∫ v, gA FA ψ (a, v)) :=
    ((measurable_gA hAd hs).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure E))).measurable
  refine AClauseIII.ae_eq_of_ae_slices (measurable_bulk hAd hs).aemeasurable hR.aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have h1 : Integrable (fun p : E × E => FA t p.1 p.2) (ReaderBzA.μT.prod volume) :=
    integrable_massA hAd t ht
  have h2 : Integrable (fun p : E × E => FA t p.1 p.2 • p.2) (ReaderBzA.μT.prod volume) :=
    integrable_momA hAd t ht
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  exact (AClauseIII.fiber_split (fderiv ℝ ψ (t, x)) hx1 hx2).symm

/-! ## Joint integrability -/

theorem gA_bound (hAd : ReaderBzA.Admissible F₀ FA) (φ : MassTest) {R C : ℝ} (hC0 : 0 ≤ C)
    (hR : ∀ t x, R < |t| → φ.toFun t x = 0)
    (hC : ∀ t ∈ Icc 0 R, ∀ x ∈ ReaderBzA.cube, ‖fderiv ℝ (psiOf φ) (t, x)‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (x : E) (hx : x ∈ ReaderBzA.cube) (v : E) :
    |gA FA (psiOf φ) ((t, x), v)| ≤
      (Icc 0 R).indicator (fun _ => C) t * (FA t x v * (1 + ‖v‖)) := by
  have hF := hAd.2.1 t ht x v
  by_cases htR : t ≤ R
  · rw [indicator_of_mem (show t ∈ Icc 0 R from ⟨ht, htR⟩)]
    simp only [gA]
    rw [abs_mul, abs_of_nonneg hF]
    have hL : |fderiv ℝ (psiOf φ) (t, x) (1, v)| ≤ C * (1 + ‖v‖) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      have hn : ‖((1 : ℝ), v)‖ ≤ 1 + ‖v‖ := by
        rw [Prod.norm_mk]
        exact max_le (by simp [norm_nonneg]) (by linarith)
      exact mul_le_mul (hC t ⟨ht, htR⟩ x hx) hn (norm_nonneg _) hC0
    nlinarith [mul_le_mul_of_nonneg_left hL hF]
  · have h0 : fderiv ℝ (psiOf φ) (t, x) = 0 :=
      fderiv_psiOf_eq_zero φ hR (t, x) (by rw [abs_of_nonneg ht]; exact not_le.mp htR)
    simp only [gA, h0, zero_apply, mul_zero, abs_zero]
    rw [indicator_of_notMem (fun h => htR h.2), zero_mul]

theorem integrable_gA (hAd : ReaderBzA.Admissible F₀ FA) (φ : MassTest) :
    Integrable (fun q : ℝ × (E × E) => gA FA (psiOf φ) ((q.1, q.2.1), q.2.2))
      (ReaderBzA.μST (Ici 0)) := by
  obtain ⟨R, hR0, hR⟩ := φ.compact_time
  obtain ⟨C, hC0, hC⟩ := bound_cube ((admissible_psiOf φ).1.continuous_fderiv (by simp)) R
  obtain ⟨Cm, hCm, hbm⟩ := hAd.2.2.2.1.2.2 R
  have hmeas : Measurable (fun q : ℝ × (E × E) => gA FA (psiOf φ) ((q.1, q.2.1), q.2.2)) :=
    (measurable_gA hAd (admissible_psiOf φ).1).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  set B : ℝ × (E × E) → ℝ≥0∞ := fun q => ENNReal.ofReal
      ((Icc 0 R).indicator (fun _ => C) q.1 * (FA q.1 q.2.1 q.2.2 * (1 + ‖q.2.2‖))) with hBdef
  have hBm : Measurable B := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    · exact hAd.1.mul (measurable_const.add (measurable_norm.comp measurable_snd.snd))
  have hae1 : ∀ᵐ q ∂(ReaderBzA.μST (Ici 0)), q.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have hae2 : ∀ᵐ q ∂(ReaderBzA.μST (Ici 0)), q.2.1 ∈ ReaderBzA.cube :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae ae_mem_cubeA)
  have hle : ∀ᵐ q ∂(ReaderBzA.μST (Ici 0)),
      ‖gA FA (psiOf φ) ((q.1, q.2.1), q.2.2)‖ₑ ≤ B q := by
    filter_upwards [hae1, hae2] with q h1 h2
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (gA_bound hAd φ hC0 hR hC q.1 h1 q.2.1 h2 q.2.2)
  have hinner : ∀ t, ∫⁻ p, B (t, p) ∂(ReaderBzA.μΩ) ≤
      (Icc 0 R).indicator (fun _ => ENNReal.ofReal C * (2 * Cm)) t := by
    intro t
    by_cases ht : t ∈ Icc 0 R
    · rw [indicator_of_mem ht]
      simp only [hBdef, indicator_of_mem ht]
      have e : ∀ p : E × E, ENNReal.ofReal (C * (FA t p.1 p.2 * (1 + ‖p.2‖))) =
          ENNReal.ofReal C * ENNReal.ofReal (FA t p.1 p.2 * (1 + ‖p.2‖)) :=
        fun p => ENNReal.ofReal_mul hC0
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact (lintegral_weight_le (hAd.2.1 t ht.1) w_one_add).trans (by gcongr; exact hbm t ht)
    · rw [indicator_of_notMem ht]
      simp [hBdef, indicator_of_notMem ht]
  have hK : ENNReal.ofReal C * (2 * Cm) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) hCm)
  calc ∫⁻ q, ‖gA FA (psiOf φ) ((q.1, q.2.1), q.2.2)‖ₑ ∂(ReaderBzA.μST (Ici 0))
      ≤ ∫⁻ q, B q ∂(ReaderBzA.μST (Ici 0)) := lintegral_mono_ae hle
    _ = ∫⁻ t, ∫⁻ p, B (t, p) ∂(ReaderBzA.μΩ) ∂((volume : Measure ℝ).restrict (Ici 0)) :=
        lintegral_prod B hBm.aemeasurable
    _ ≤ ∫⁻ t, (Icc 0 R).indicator (fun _ => ENNReal.ofReal C * (2 * Cm)) t
          ∂((volume : Measure ℝ).restrict (Ici 0)) := lintegral_mono hinner
    _ = (ENNReal.ofReal C * (2 * Cm)) * ((volume : Measure ℝ).restrict (Ici 0)) (Icc 0 R) :=
        lintegral_indicator_const measurableSet_Icc _
    _ < ⊤ := ENNReal.mul_lt_top hK
        (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top)

/-! ## The frozen bulk integrand -/

theorem frozen_lift_ae (φ : MassTest) :
    (fun q : ℝ × (E × E) => Fd FA q.1 (liftA q.2) * φ.transportDerivative q.1 (liftA q.2))
      =ᵐ[ReaderBzA.μST (Ici 0)] fun q => gA FA (psiOf φ) ((q.1, q.2.1), q.2.2) := by
  have h2 : ∀ᵐ q ∂(ReaderBzA.μST (Ici 0)), q.2.1 ∈ ReaderBzA.cube :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae ae_mem_cubeA)
  filter_upwards [h2] with q hq
  simp only [transport_eq, Fd, gA, liftA, repr_proj hq]

theorem measurable_frozen (hAd : ReaderBzA.Admissible F₀ FA) (φ : MassTest) :
    Measurable (fun p : SpaceTimePhase => Fd FA p.1 p.2 * φ.transportDerivative p.1 p.2) := by
  have hm1 : Measurable (fun p : SpaceTimePhase => Fd FA p.1 p.2) :=
    hAd.1.comp (measurable_fst.prodMk
      ((measurable_reprA.comp measurable_snd.fst).prodMk measurable_snd.snd))
  have hm : Measurable (fun p : SpaceTimePhase =>
      (((p.1, torusRepresentative p.2.1) : ℝ × E), ((1 : ℝ), p.2.2))) :=
    (measurable_fst.prodMk (measurable_reprA.comp measurable_snd.fst)).prodMk
      (measurable_const.prodMk measurable_snd.snd)
  simp_rw [transport_eq]
  exact hm1.mul ((AClauseIII.continuous_dpsi (admissible_psiOf φ).1).measurable.comp hm)

/-- **Target 1**: the frozen field `local_mass_integrable` for `Fd`. -/
theorem local_mass_integrable (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ φ : MassTest, IntegrableOn
      (fun p : SpaceTimePhase => Fd FA p.1 p.2 * φ.transportDerivative p.1 p.2)
      nonnegativeTimes := by
  intro φ
  have hmp := measurePreserving_liftAST (Ici (0 : ℝ))
  show Integrable _ ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes)
  rw [AClauseIII.restrict_nonneg_eq, ← hmp.map_eq]
  refine (integrable_map_measure (measurable_frozen hAd φ).aestronglyMeasurable
    hmp.measurable.aemeasurable).2 ?_
  exact (integrable_gA hAd φ).congr (frozen_lift_ae φ).symm

theorem bulk_integral_eq (hAd : ReaderBzA.Admissible F₀ FA) (φ : MassTest) :
    (∫ p in nonnegativeTimes, Fd FA p.1 p.2 * φ.transportDerivative p.1 p.2) =
      ∫ a, bulk FA (psiOf φ) a ∂(AClauseIII.νA) := by
  have hmp := measurePreserving_liftAST (Ici (0 : ℝ))
  have hint := AClauseIII.integrable_assoc (integrable_gA hAd φ)
  calc _ = ∫ p, Fd FA p.1 p.2 * φ.transportDerivative p.1 p.2
          ∂(Measure.map (fun q : ℝ × (E × E) => (q.1, liftA q.2)) (ReaderBzA.μST (Ici 0))) := by
        rw [AClauseIII.restrict_nonneg_eq, hmp.map_eq]
    _ = ∫ q, Fd FA q.1 (liftA q.2) * φ.transportDerivative q.1 (liftA q.2)
          ∂(ReaderBzA.μST (Ici 0)) :=
        integral_map hmp.measurable.aemeasurable (measurable_frozen hAd φ).aestronglyMeasurable
    _ = ∫ q, gA FA (psiOf φ) ((q.1, q.2.1), q.2.2) ∂(ReaderBzA.μST (Ici 0)) :=
        integral_congr_ae (frozen_lift_ae φ)
    _ = ∫ w, gA FA (psiOf φ) w ∂(AClauseIII.νA.prod volume) := AClauseIII.integral_assoc _
    _ = ∫ a, ∫ v, gA FA (psiOf φ) (a, v) ∂volume ∂(AClauseIII.νA) := integral_prod _ hint
    _ = _ := integral_congr_ae (bulk_ae_eq hAd (admissible_psiOf φ).1).symm

/-! ## The initial term -/

theorem init_eq (hD : ReaderBzA.AdmissibleDatum F₀) (φ : MassTest) :
    (∫ x, (∫ v, F₀ x v) * psiOf φ (0, x) ∂(ReaderBzA.μT)) =
      ∫ z, f0d F₀ z * φ.toFun 0 z.1 := by
  obtain ⟨R, hR0, hR⟩ := φ.compact_time
  obtain ⟨B, hB0, hB⟩ := bound_cube (admissible_psiOf φ).1.continuous R
  set h : E × E → ℝ := fun p => F₀ p.1 p.2 * psiOf φ (0, p.1) with hh
  have hF : Integrable (fun p : E × E => F₀ p.1 p.2 * 1) ReaderBzA.μΩ :=
    integrable_weight hD.1 hD.2.1 hD.2.2.2 measurable_const (fun _ => zero_le_one) w_one
  have hmeas : Measurable h :=
    hD.1.mul ((admissible_psiOf φ).1.continuous.measurable.comp
      (measurable_const.prodMk measurable_fst))
  have hae : ∀ᵐ p ∂(ReaderBzA.μΩ), p.1 ∈ ReaderBzA.cube :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_cubeA
  have hint : Integrable h (ReaderBzA.μT.prod volume) := by
    refine (hF.const_mul B).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    rw [hh, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hD.2.1 _ _), mul_one]
    have := hB 0 ⟨le_rfl, hR0.le⟩ p.1 hp
    nlinarith [hD.2.1 p.1 p.2]
  calc (∫ x, (∫ v, F₀ x v) * psiOf φ (0, x) ∂(ReaderBzA.μT))
      = ∫ x, ∫ v, h (x, v) ∂volume ∂(ReaderBzA.μT) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hh]
        rw [integral_mul_const]
    _ = ∫ p, h p ∂(ReaderBzA.μT.prod volume) := (integral_prod h hint).symm
    _ = ∫ z, h (lowerA z) :=
        (measurePreserving_lowerA.integral_comp measurableEmbedding_lowerA h).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hh, lowerA, psiOf, proj_repr]

/-! ## Local mass -/

/-- **Target 2**: the frozen field `local_mass` for `Fd`, `f0d`. -/
theorem local_mass (hD : ReaderBzA.AdmissibleDatum F₀) (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ φ : MassTest,
      (∫ p in nonnegativeTimes, Fd FA p.1 p.2 * φ.transportDerivative p.1 p.2) +
        (∫ z, f0d F₀ z * φ.toFun 0 z.1) = 0 := by
  intro φ
  have h : (∫ p, bulk FA (psiOf φ) p ∂(AClauseIII.νA)) +
      (∫ x, (∫ v, F₀ x v) * psiOf φ (0, x) ∂(ReaderBzA.μT)) = 0 :=
    (hAd.2.2.2.2.2.1 (psiOf φ) (admissible_psiOf φ)).2.2
  rw [bulk_integral_eq hAd φ, ← init_eq hD φ]
  exact h

end ClosureBz.DMass

#print axioms ClosureBz.DMass.Fd_proj
#print axioms ClosureBz.DMass.f0d_proj
#print axioms ClosureBz.DMass.local_mass_integrable
#print axioms ClosureBz.DMass.local_mass
