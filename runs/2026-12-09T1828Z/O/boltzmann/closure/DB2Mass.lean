import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BTorus
import Closure.BTest
import Closure.AClauseIII
import Closure.B2Head
import Closure.B2III

/-!
# W24 `DB2Mass` (run 2026-12-09T1828Z, wave 6): reader B2 ⇒ frozen′, local mass

From reader B2's admissible solution `FB` with datum `F₀`, the descended frozen objects
`Fd t z = FB t (repX z.1, z.2)` and `f0d z = F₀ (repX z.1, z.2)` satisfy the
`AdmissibleGlobal` fields `local_mass_integrable` and `local_mass`.

Plan (the converse of `B2III`'s local mass step; its helpers are reused with `Ft := Fd FB`).
1. `Fd_lift`, `f0d_lift`: `Fd t (liftP p) = FB t p` (`t ≥ 0`) and `f0d (liftP p) = F₀ p`,
   by `PerX` iterated over integer shifts (`Test.periodic_repX`).
2. A frozen `MassTest φ` gives `psiB φ t x = φ.toFun t (piX x)`, with `TestOKx (psiB φ)`;
   `B2III.Gψ (psiB φ)` is the frozen lift of `φ` (`rfl`), so the frozen integrand is literally
   `B2III.Kf (Fd FB) (psiB φ)`.
3. Bounds: `DG` is bounded on `[0,R] × cube` and vanishes for `R < |t|`; `ψ 0` is bounded.
4. Moments: `∫⁻ ofReal (g w) dΩμ ≤ 2 · (B2 moment of g)` for `w ≤ 2 (1 + |v|²)`; so
   `FB t`, `FB t • v`, `F₀` are `Ωμ`-integrable.
5. Joint integrability of `fK ((t,x),v) = Fd t (liftP (x,v)) DG(t,x)(1,v)` on
   `(vol|Ici 0) × μΩ` by `|fK| ≤ 1_{[0,R]}(t) C FB (1 + |v|)` (x ∈ cube, t ≥ 0) and Tonelli.
   Transport by `measurePreserving_liftST` and `B2III.Kf_lift_ae` gives
   `local_mass_integrable`.
6. The frozen integral is `∫ fK d(νB × vol) = ∫ bulkB dνB` (`integral_assoc`, Fubini,
   `fiber_split` as in `B2III.bulkB_ae_eq`).
7. B2's integrand `=ᵐ intB (Fd FB) ψ = bulkB` on `(vol|Ioi 0) × (vol|cube) = νB`.
8. The initial term: `∫_cube (∫ F₀ dv) ψ 0 = ∫ f0d · φ.toFun 0` (Fubini, `integral_liftP`).
9. Combine with B2's local mass clause.
-/

noncomputable section

namespace ClosureBz.DB2Mass

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal

/-! ## The descended objects -/

/-- The frozen evolution descended from reader B2's `FB`. -/
abbrev Fd (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)

/-- The frozen datum descended from reader B2's `F₀`. -/
abbrev f0d (F₀ : ReaderBzB2.Ph → ℝ) : Density :=
  fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)

example (FB : ℝ → ReaderBzB2.Ph → ℝ) :
    Fd FB = fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2) := rfl
example (F₀ : ReaderBzB2.Ph → ℝ) :
    f0d F₀ = fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2) := rfl

variable {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}

theorem Fd_lift (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Fd FB t (liftP p) = FB t p :=
  ClosureBz.Test.periodic_repX (φ := fun _ x v => FB t (x, v))
    (fun _ x v i => congrFun (hAd.2.2.1 t ht x i) v) t p.1 p.2

theorem f0d_lift (hD : ReaderBzB2.DatumOK F₀) (p : ReaderBzB2.Ph) :
    f0d F₀ (liftP p) = F₀ p :=
  ClosureBz.Test.periodic_repX (φ := fun _ x v => F₀ (x, v))
    (fun _ x v i => congrFun (hD.2.2.1 x i) v) 0 p.1 p.2

theorem measurable_Fd (hAd : ReaderBzB2.Admissible F₀ FB) :
    Measurable (Function.uncurry (Fd FB)) := by
  show Measurable (fun p : ℝ × Phase => FB p.1 (ClosureBz.Torus.repX p.2.1, p.2.2))
  exact hAd.1.comp (measurable_fst.prodMk
    ((measurable_repX.comp measurable_snd.fst).prodMk measurable_snd.snd))

/-! ## The B2 test of a frozen mass test -/

/-- Reader B2's `ψ(t,x)` from a frozen mass test. -/
def psiB (φ : MassTest) (t : ℝ) (x : ReaderBzB2.Sp) : ℝ := φ.toFun t (piX x)

theorem testOKx (φ : MassTest) : ReaderBzB2.TestOKx (psiB φ) := by
  obtain ⟨R, hR0, hR⟩ := φ.compact_time
  refine ⟨?_, fun t x i => ?_, R + 1, fun t x ht => hR t _ ?_⟩
  · exact φ.regular.comp (contDiff_fst.prodMk (PiLp.contDiff_toLp.comp contDiff_snd))
  · show φ.toFun t (piX (x + Pi.single i 1)) = φ.toFun t (piX x)
    rw [ClosureBz.B2Head.piX_add_single]
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem frozen_eq_Kf (φ : MassTest) :
    (fun p : SpaceTimePhase => Fd FB p.1 p.2 * φ.transportDerivative p.1 p.2) =
      B2III.Kf (Fd FB) (psiB φ) := rfl

theorem fderiv_G_eq_zero (φ : MassTest) {R : ℝ}
    (hR : ∀ t x, R < |t| → φ.toFun t x = 0) (p : ℝ × Velocity) (hp : R < |p.1|) :
    fderiv ℝ (B2III.Gψ (psiB φ)) p = 0 := by
  have hev : B2III.Gψ (psiB φ) =ᶠ[nhds p] fun _ => (0 : ℝ) := by
    have hm : {q : ℝ × Velocity | R < |q.1|} ∈ nhds p :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds hp
    filter_upwards [hm] with q hq
    exact hR _ _ hq
  rw [hev.fderiv_eq]
  simp

theorem bound_cube {F' : Type*} [NormedAddCommGroup F'] {g : ℝ × Velocity → F'}
    (hg : Continuous g) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 R, ∀ x ∈ ReaderBzC.cube, ‖g (t, WithLp.toLp 2 x)‖ ≤ C := by
  set K : Set Velocity := (WithLp.toLp 2) '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1)
    with hKdef
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp _ _)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x hx => le_trans ?_ (le_max_left _ _)⟩
  exact hC _ ⟨ht, ⟨x, fun i _ => Ico_subset_Icc_self (hx i (mem_univ i)), rfl⟩⟩

/-! ## Moment bounds -/

theorem lintegral_weight_le {g : ReaderBzB2.Ph → ℝ} (hg0 : ∀ p, 0 ≤ g p) {w : Velocity → ℝ}
    (hw : ∀ v, w v ≤ 2 * (1 + ‖v‖ ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (g p * w p.2) ∂(ReaderBzB2.Ωμ) ≤
      2 * ∫⁻ p, ENNReal.ofReal (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|)) ∂(ReaderBzB2.Ωμ) := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  have h0 := hg0 p
  have hl := abs_nonneg (Real.log (g p))
  have h1 := mul_le_mul_of_nonneg_left (hw p.2) h0
  calc ENNReal.ofReal (g p * w p.2)
      ≤ ENNReal.ofReal (2 * (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|))) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg h0 hl]
    _ = 2 * ENNReal.ofReal (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

theorem integrable_weight {g : ReaderBzB2.Ph → ℝ} (hgm : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hg : ∫⁻ p, ENNReal.ofReal (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|)) ∂(ReaderBzB2.Ωμ) < ⊤)
    {w : Velocity → ℝ} (hwm : Measurable w) (hw0 : ∀ v, 0 ≤ w v)
    (hw : ∀ v, w v ≤ 2 * (1 + ‖v‖ ^ 2)) :
    Integrable (fun p : ReaderBzB2.Ph => g p * w p.2) ReaderBzB2.Ωμ := by
  refine ⟨(hgm.mul (hwm.comp measurable_snd)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => mul_nonneg (hg0 _) (hw0 _))]
  exact lt_of_le_of_lt (lintegral_weight_le hg0 hw) (ENNReal.mul_lt_top (by simp) hg)

theorem w_one (v : Velocity) : (1 : ℝ) ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖]
theorem w_norm (v : Velocity) : ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
theorem w_one_add (v : Velocity) : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

theorem measurable_slice (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) : Measurable (FB t) :=
  hAd.1.comp (measurable_const.prodMk measurable_id)

theorem moment_lt_top (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ p, ENNReal.ofReal (FB t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB t p)|)) ∂(ReaderBzB2.Ωμ)
      < ⊤ := by
  obtain ⟨C, hC⟩ := hAd.2.2.2.2.2.2.1 t ht
  exact lt_of_le_of_lt (hC t ⟨ht, le_rfl⟩) ENNReal.coe_lt_top

theorem integrable_mom (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : ReaderBzB2.Ph => FB t p • p.2) ReaderBzB2.Ωμ := by
  have h := integrable_weight (measurable_slice hAd t) (hAd.2.1 t ht) (moment_lt_top hAd t ht)
    measurable_norm (fun v => norm_nonneg v) w_norm
  refine h.mono' ((measurable_slice hAd t).smul measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hAd.2.1 t ht _)]

theorem integrable_datum (hD : ReaderBzB2.DatumOK F₀) : Integrable F₀ ReaderBzB2.Ωμ := by
  have h := integrable_weight hD.1 hD.2.1 hD.2.2.2.2 (w := fun _ => 1) measurable_const
    (fun _ => zero_le_one) w_one
  simpa using h

/-! ## Joint integrability -/

theorem fK_bound (hAd : ReaderBzB2.Admissible F₀ FB) (φ : MassTest) {R C : ℝ} (hC0 : 0 ≤ C)
    (hR : ∀ t x, R < |t| → φ.toFun t x = 0)
    (hC : ∀ t ∈ Icc 0 R, ∀ x ∈ ReaderBzC.cube,
      ‖fderiv ℝ (B2III.Gψ (psiB φ)) (t, WithLp.toLp 2 x)‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (x : ReaderBzB2.Sp) (hx : x ∈ ReaderBzC.cube) (v : Velocity) :
    |B2III.fK (Fd FB) (psiB φ) ((t, x), v)| ≤
      (Icc 0 R).indicator (fun _ => C) t * (FB t (x, v) * (1 + ‖v‖)) := by
  have hF := hAd.2.1 t ht (x, v)
  have hL0 : Fd FB t (liftP (x, v)) = FB t (x, v) := Fd_lift hAd t ht (x, v)
  by_cases htR : t ≤ R
  · rw [indicator_of_mem (show t ∈ Icc 0 R from ⟨ht, htR⟩)]
    simp only [B2III.fK]
    rw [hL0, abs_mul, abs_of_nonneg hF]
    have hL : |fderiv ℝ (B2III.Gψ (psiB φ)) (t, WithLp.toLp 2 x) (1, v)| ≤ C * (1 + ‖v‖) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      have hn : ‖((1 : ℝ), v)‖ ≤ 1 + ‖v‖ := by
        rw [Prod.norm_mk]
        exact max_le (by simp [norm_nonneg]) (by linarith)
      exact mul_le_mul (hC t ⟨ht, htR⟩ x hx) hn (norm_nonneg _) hC0
    nlinarith [mul_le_mul_of_nonneg_left hL hF]
  · have h0 : fderiv ℝ (B2III.Gψ (psiB φ)) (t, WithLp.toLp 2 x) = 0 :=
      fderiv_G_eq_zero φ hR _ (by rw [abs_of_nonneg ht]; exact not_le.mp htR)
    simp only [B2III.fK, h0, zero_apply, mul_zero, abs_zero]
    rw [indicator_of_notMem (fun h => htR h.2), zero_mul]

/-- The reader-side measure on `ℝ × Ω`. -/
abbrev μq : Measure (ℝ × (ReaderBzB2.Sp × Velocity)) :=
  ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ

theorem integrable_fKq (hAd : ReaderBzB2.Admissible F₀ FB) (φ : MassTest) :
    Integrable (fun q : ℝ × (ReaderBzB2.Sp × Velocity) =>
      B2III.fK (Fd FB) (psiB φ) ((q.1, q.2.1), q.2.2)) μq := by
  obtain ⟨R, hR0, hR⟩ := φ.compact_time
  obtain ⟨C, hC0, hC⟩ := bound_cube ((B2III.contDiff_G (testOKx φ)).continuous_fderiv
    (by simp)) R
  obtain ⟨Cm, hbm⟩ := hAd.2.2.2.2.2.2.1 R hR0.le
  have hmeas : Measurable (fun q : ℝ × (ReaderBzB2.Sp × Velocity) =>
      B2III.fK (Fd FB) (psiB φ) ((q.1, q.2.1), q.2.2)) :=
    (B2III.measurable_fK (measurable_Fd hAd) (testOKx φ)).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  set B : ℝ × (ReaderBzB2.Sp × Velocity) → ℝ≥0∞ := fun q => ENNReal.ofReal
      ((Icc 0 R).indicator (fun _ => C) q.1 * (FB q.1 q.2 * (1 + ‖q.2.2‖))) with hBdef
  have hBm : Measurable B := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    · exact hAd.1.mul (measurable_const.add (measurable_norm.comp measurable_snd.snd))
  have hae1 : ∀ᵐ q ∂μq, q.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have hae2 : ∀ᵐ q ∂μq, q.2.1 ∈ ReaderBzC.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_mem_cube)
  have hle : ∀ᵐ q ∂μq,
      ‖B2III.fK (Fd FB) (psiB φ) ((q.1, q.2.1), q.2.2)‖ₑ ≤ B q := by
    filter_upwards [hae1, hae2] with q h1 h2
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (fK_bound hAd φ hC0 hR hC q.1 h1 q.2.1 h2 q.2.2)
  have hinner : ∀ t, ∫⁻ p, B (t, p) ∂(ReaderBzC.μΩ) ≤
      (Icc 0 R).indicator (fun _ => ENNReal.ofReal C * (2 * (Cm : ℝ≥0∞))) t := by
    intro t
    by_cases ht : t ∈ Icc 0 R
    · rw [indicator_of_mem ht]
      simp only [hBdef, indicator_of_mem ht]
      have e : ∀ p : ReaderBzB2.Ph, ENNReal.ofReal (C * (FB t p * (1 + ‖p.2‖))) =
          ENNReal.ofReal C * ENNReal.ofReal (FB t p * (1 + ‖p.2‖)) :=
        fun p => ENNReal.ofReal_mul hC0
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      have h1 := lintegral_weight_le (hAd.2.1 t ht.1) w_one_add
      exact h1.trans (by gcongr; exact hbm t ht)
    · rw [indicator_of_notMem ht]
      simp [hBdef, indicator_of_notMem ht]
  have hK : ENNReal.ofReal C * (2 * (Cm : ℝ≥0∞)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)
  calc ∫⁻ q, ‖B2III.fK (Fd FB) (psiB φ) ((q.1, q.2.1), q.2.2)‖ₑ ∂μq
      ≤ ∫⁻ q, B q ∂μq := lintegral_mono_ae hle
    _ = ∫⁻ t, ∫⁻ p, B (t, p) ∂(ReaderBzC.μΩ) ∂((volume : Measure ℝ).restrict (Ici 0)) :=
        lintegral_prod B hBm.aemeasurable
    _ ≤ ∫⁻ t, (Icc 0 R).indicator (fun _ => ENNReal.ofReal C * (2 * (Cm : ℝ≥0∞))) t
          ∂((volume : Measure ℝ).restrict (Ici 0)) := lintegral_mono hinner
    _ = (ENNReal.ofReal C * (2 * (Cm : ℝ≥0∞))) *
          ((volume : Measure ℝ).restrict (Ici 0)) (Icc 0 R) :=
        lintegral_indicator_const measurableSet_Icc _
    _ < ⊤ := ENNReal.mul_lt_top hK
        (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top)

/-- **Target 1**: the frozen field `local_mass_integrable` for `Fd`. -/
theorem local_mass_integrable (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ φ : MassTest, IntegrableOn
      (fun p : SpaceTimePhase => Fd FB p.1 p.2 * φ.transportDerivative p.1 p.2)
      nonnegativeTimes := by
  intro φ
  have hmp := measurePreserving_liftST
  show Integrable (B2III.Kf (Fd FB) (psiB φ))
    ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes)
  rw [← hmp.map_eq]
  refine (integrable_map_measure
    (B2III.measurable_Kf (measurable_Fd hAd) (testOKx φ)).aestronglyMeasurable
    hmp.measurable.aemeasurable).2 ?_
  exact (integrable_fKq hAd φ).congr (B2III.Kf_lift_ae (Ft := Fd FB) (ψ := psiB φ)).symm

/-! ## The frozen bulk integral -/

theorem bulkB_ae_eq (hAd : ReaderBzB2.Admissible F₀ FB) (φ : MassTest) :
    B2III.bulkB (Fd FB) (psiB φ) =ᵐ[B2III.νB]
      fun a => ∫ v, B2III.fK (Fd FB) (psiB φ) (a, v) := by
  have hint := (B2III.integrable_assoc (integrable_fKq hAd φ)).integral_prod_left
  refine ClosureBz.AClauseIII.ae_eq_of_ae_slices
    (B2III.measurable_bulkB (measurable_Fd hAd) (testOKx φ)).aemeasurable
    hint.aestronglyMeasurable.aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have ht' : (0 : ℝ) ≤ t := ht
  have h1 : Integrable (fun p : ReaderBzB2.Sp × Velocity => Fd FB t (liftP p)) ReaderBzC.μΩ :=
    (hAd.2.2.2.1 t ht').congr (Eventually.of_forall fun p => (Fd_lift hAd t ht' p).symm)
  have h2 : Integrable (fun p : ReaderBzB2.Sp × Velocity => Fd FB t (liftP p) • p.2)
      ReaderBzC.μΩ :=
    (integrable_mom hAd t ht').congr
      (Eventually.of_forall fun p => by simp only [Fd_lift hAd t ht' p])
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  have hs := ClosureBz.AClauseIII.fiber_split
    (fderiv ℝ (B2III.Gψ (psiB φ)) (t, WithLp.toLp 2 x)) hx1 hx2
  simp only [B2III.bulkB, B2III.fK]
  rw [hs, B2III.j_eq hx2]

theorem bulk_integral_eq (hAd : ReaderBzB2.Admissible F₀ FB) (φ : MassTest) :
    (∫ p in nonnegativeTimes, Fd FB p.1 p.2 * φ.transportDerivative p.1 p.2) =
      ∫ a, B2III.bulkB (Fd FB) (psiB φ) a ∂(B2III.νB) := by
  have hmp := measurePreserving_liftST
  have hq := integrable_fKq hAd φ
  have hint := B2III.integrable_assoc hq
  rw [frozen_eq_Kf]
  calc (∫ p in nonnegativeTimes, B2III.Kf (Fd FB) (psiB φ) p)
      = ∫ p, B2III.Kf (Fd FB) (psiB φ) p
          ∂(Measure.map (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2)) μq) := by
        rw [hmp.map_eq]
    _ = ∫ q, B2III.Kf (Fd FB) (psiB φ) (q.1, liftP q.2) ∂μq :=
        integral_map hmp.measurable.aemeasurable
          (B2III.measurable_Kf (measurable_Fd hAd) (testOKx φ)).aestronglyMeasurable
    _ = ∫ q, B2III.fK (Fd FB) (psiB φ) ((q.1, q.2.1), q.2.2) ∂μq :=
        integral_congr_ae B2III.Kf_lift_ae
    _ = ∫ w, B2III.fK (Fd FB) (psiB φ) w ∂(B2III.νB.prod volume) := B2III.integral_assoc _
    _ = ∫ a, ∫ v, B2III.fK (Fd FB) (psiB φ) (a, v) ∂volume ∂(B2III.νB) := integral_prod _ hint
    _ = _ := integral_congr_ae (bulkB_ae_eq hAd φ).symm

/-! ## B2's bulk integral -/

/-- Reader B2's local-mass integrand for `FB`, verbatim. -/
def intFB (FB : ℝ → ReaderBzB2.Ph → ℝ) (ψ : ℝ → ReaderBzB2.Sp → ℝ) :
    ℝ × ReaderBzB2.Sp → ℝ := fun q =>
  (∫ v, FB q.1 (q.2, v)) * deriv (fun s => ψ s q.2) q.1 +
    fderiv ℝ (fun y => ψ q.1 y) q.2 (fun i => ∫ v : ReaderBzB2.Vel, v i * FB q.1 (q.2, v))

theorem intFB_ae (hAd : ReaderBzB2.Admissible F₀ FB) (ψ : ℝ → ReaderBzB2.Sp → ℝ) :
    intFB FB ψ =ᵐ[((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzB2.cube)] B2III.intB (Fd FB) ψ := by
  have h : ∀ᵐ q ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzB2.cube)), q.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with q hq
  have e : (fun v : Velocity => Fd FB q.1 (liftP (q.2, v))) = fun v => FB q.1 (q.2, v) :=
    funext fun v => Fd_lift hAd q.1 (le_of_lt hq) (q.2, v)
  have e2 : (fun i : Fin 3 => ∫ v : ReaderBzB2.Vel, v i * Fd FB q.1 (liftP (q.2, v))) =
      fun i => ∫ v : ReaderBzB2.Vel, v i * FB q.1 (q.2, v) := by
    funext i
    congr 1
    funext v
    rw [Fd_lift hAd q.1 (le_of_lt hq) (q.2, v)]
  show _ = (∫ v, Fd FB q.1 (liftP (q.2, v))) * deriv (fun s => ψ s q.2) q.1 +
    fderiv ℝ (fun y => ψ q.1 y) q.2
      (fun i => ∫ v : ReaderBzB2.Vel, v i * Fd FB q.1 (liftP (q.2, v)))
  rw [e, e2]
  rfl

theorem b2_integral_eq (hAd : ReaderBzB2.Admissible F₀ FB) (φ : MassTest) :
    (∫ q, intFB FB (psiB φ) q ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzB2.cube))) =
      ∫ a, B2III.bulkB (Fd FB) (psiB φ) a ∂(B2III.νB) := by
  rw [integral_congr_ae (intFB_ae hAd (psiB φ)), B2III.intB_eq (testOKx φ), B2III.meas_eq]

/-! ## The initial term -/

theorem init_eq (hD : ReaderBzB2.DatumOK F₀) (φ : MassTest) :
    (∫ x in ReaderBzB2.cube, (∫ v, F₀ (x, v)) * psiB φ 0 x) =
      ∫ z, f0d F₀ z * φ.toFun 0 z.1 := by
  set h : Phase → ℝ := fun z => f0d F₀ z * φ.toFun 0 z.1 with hhdef
  have hJ : (fun p : ReaderBzB2.Sp × Velocity => F₀ p * psiB φ 0 p.1) =
      fun p => h (liftP p) := by
    funext p
    simp only [hhdef]
    rw [f0d_lift hD p]
    rfl
  have hc : Continuous (psiB φ 0) :=
    (testOKx φ).1.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := B2III.bound_rep hc
  have hB' : ∀ y : ReaderBzB2.Sp, ‖psiB φ 0 y‖ ≤ B := by
    intro y
    have e : psiB φ 0 (repX (piX y)) = psiB φ 0 y := by
      show φ.toFun 0 (piX (repX (piX y))) = φ.toFun 0 (piX y)
      rw [piX_repX]
    rw [← e]
    exact hB _
  have hJi : Integrable (fun p : ReaderBzB2.Sp × Velocity => F₀ p * psiB φ 0 p.1)
      ReaderBzC.μΩ :=
    (integrable_datum hD).mul_bdd (c := B)
      (hc.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hB' p.1)
  have einit : (fun x : ReaderBzB2.Sp => (∫ v, F₀ (x, v)) * psiB φ 0 x) =
      fun x => ∫ v, F₀ (x, v) * psiB φ 0 x := by
    funext x
    rw [integral_mul_const]
  show (∫ x in ReaderBzC.cube, (∫ v, F₀ (x, v)) * psiB φ 0 x) = _
  rw [einit, ← integral_prod _ hJi]
  change (∫ p, F₀ p * psiB φ 0 p.1 ∂(ReaderBzC.μΩ)) = _
  rw [hJ, integral_liftP h]

/-! ## Local mass -/

/-- **Target 2**: the frozen field `local_mass` for `Fd`, `f0d`. -/
theorem local_mass (hD : ReaderBzB2.DatumOK F₀) (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ φ : MassTest,
      (∫ p in nonnegativeTimes, Fd FB p.1 p.2 * φ.transportDerivative p.1 p.2) +
        (∫ z, f0d F₀ z * φ.toFun 0 z.1) = 0 := by
  intro φ
  have h := hAd.2.2.2.2.2.2.2.2.2.1 (psiB φ) (testOKx φ)
  have hE : (∫ q, intFB FB (psiB φ) q ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod
      ((volume : Measure ReaderBzB2.Sp).restrict ReaderBzB2.cube))) +
      (∫ x in ReaderBzB2.cube, (∫ v, F₀ (x, v)) * psiB φ 0 x) = 0 := h.2
  rw [bulk_integral_eq hAd φ, ← init_eq hD φ, ← b2_integral_eq hAd φ]
  exact hE

/-- Fit check: the two targets have, term for term, the types of the `AdmissibleGlobal` fields
`local_mass_integrable` and `local_mass` at `F := Fd FB`, `f₀ := f0d F₀`. -/
example (h : AdmissibleGlobal (f0d F₀) (Fd FB)) (hD : ReaderBzB2.DatumOK F₀)
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    h.local_mass_integrable = local_mass_integrable hAd ∧
      h.local_mass = local_mass hD hAd := ⟨rfl, rfl⟩

end ClosureBz.DB2Mass

#print axioms ClosureBz.DB2Mass.Fd_lift
#print axioms ClosureBz.DB2Mass.f0d_lift
#print axioms ClosureBz.DB2Mass.local_mass_integrable
#print axioms ClosureBz.DB2Mass.local_mass
