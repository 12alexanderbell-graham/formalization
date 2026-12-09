import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BColl
import Closure.BFiber

/-!
# W7a `BCollA` (run 2026-12-09T1828Z, wave 2): the collision integrability clauses

For a frozen solution `AdmissibleGlobal f₀ F` and a good representative `Ft` (jointly measurable,
pointwise nonnegative, `Ft t = F t` a.e. for `t ≥ 0`), reader C's solution
`Fl t p = Ft t (liftP p)` satisfies
* `collision_integrable` : reader C's `IsAdmissible` conjunct (ii) on `Q^±/(1+G)`;
* `early` : the `∫⁻ gainQ < ⊤`, `∫⁻ lossQ < ⊤` conjuncts of `reading_main` on `[0,T]`
  (from the frozen `StrongEarly T F`).

Reusable helpers (wave 3):
* `fibers_Ft` : for `T ≥ 0`, a.e. on `boundedTimes T` both collision fibers of `Ft` are integrable;
* `measurable_gainK`, `measurable_lossK` : the `ℝ≥0∞` gain/loss of `Ft` are jointly measurable;
* `gainQ_eq_gainK`, `lossQ_eq_lossK`, `Gof_eq` : reader C's objects at `(t, p)` are the
  `Ft` objects at `(t, liftP p)`;
* `lintegral_lt_top_of_slices` : a measurable `ℝ≥0∞` function on `boundedTimes T` that agrees
  a.e. slice-wise with `ofReal` of an integrable function has finite integral.
-/

noncomputable section

namespace ClosureBz.CollA

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

/-! ### The measure on `boundedTimes T` as a product -/

theorem restrict_boundedTimes (T : ℝ) :
    (volume : Measure SpaceTimePhase).restrict (boundedTimes T) =
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Phase) := by
  rw [boundedTimes, ← Measure.restrict_univ (μ := (volume : Measure Phase)),
    Measure.prod_restrict]
  rfl

/-- A measurable `ℝ≥0∞` function agreeing, for a.e. time and a.e. phase point, with `ofReal` of a
function integrable on `boundedTimes T` has finite integral over `boundedTimes T`. -/
theorem lintegral_lt_top_of_slices {T : ℝ} {K : SpaceTimePhase → ℝ≥0∞} (hK : Measurable K)
    {h : SpaceTimePhase → ℝ} (hh : IntegrableOn h (boundedTimes T))
    (hKh : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), ∀ᵐ z ∂(volume : Measure Phase),
      K (t, z) = ENNReal.ofReal (h (t, z))) :
    ∫⁻ p in boundedTimes T, K p < ⊤ := by
  have hh' : Integrable h (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Phase)) := by
    rw [← restrict_boundedTimes]; exact hh
  rw [restrict_boundedTimes, lintegral_prod _ hK.aemeasurable]
  calc ∫⁻ t, ∫⁻ z, K (t, z) ∂(volume : Measure Phase) ∂((volume : Measure ℝ).restrict (Icc 0 T))
      = ∫⁻ t, ∫⁻ z, ENNReal.ofReal (h (t, z)) ∂(volume : Measure Phase)
          ∂((volume : Measure ℝ).restrict (Icc 0 T)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hKh] with t ht
        exact lintegral_congr_ae ht
    _ = ∫⁻ p, ENNReal.ofReal (h p)
          ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Phase)) :=
        (lintegral_prod _ hh'.aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
    _ < ⊤ := hh'.lintegral_lt_top

/-! ### The `ℝ≥0∞` gain and loss of `Ft` on space-time -/

/-- The `ℝ≥0∞` gain of `Ft` at a space-time point. -/
def gainK (Ft : Evolution) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel p.2.2 q.1 q.2 *
    Ft p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) * Ft p.1 (p.2.1, scatterRight p.2.2 q.1 q.2))
    ∂((volume : Measure Velocity).prod sphereArea)

/-- The `ℝ≥0∞` loss of `Ft` at a space-time point. -/
def lossK (Ft : Evolution) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel p.2.2 q.1 q.2 *
    Ft p.1 p.2 * Ft p.1 (p.2.1, q.1))
    ∂((volume : Measure Velocity).prod sphereArea)

lemma continuous_kernel_st :
    Continuous fun c : SpaceTimePhase × (Velocity × Sphere) => collisionKernel c.1.2.2 c.2.1 c.2.2 := by
  unfold collisionKernel normalComponent; fun_prop

lemma continuous_scatterLeft_st :
    Continuous fun c : SpaceTimePhase × (Velocity × Sphere) => scatterLeft c.1.2.2 c.2.1 c.2.2 := by
  unfold scatterLeft normalComponent; fun_prop

lemma continuous_scatterRight_st :
    Continuous fun c : SpaceTimePhase × (Velocity × Sphere) => scatterRight c.1.2.2 c.2.1 c.2.2 := by
  unfold scatterRight normalComponent; fun_prop

/-- The gain integrand of `Ft`, on `SpaceTimePhase × (ℝ³ × S²)`. -/
lemma measurable_gainIntegrand {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable fun c : SpaceTimePhase × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2 * Ft c.1.1 (c.1.2.1, scatterLeft c.1.2.2 c.2.1 c.2.2) *
        Ft c.1.1 (c.1.2.1, scatterRight c.1.2.2 c.2.1 c.2.2) := by
  have hL : Measurable fun c : SpaceTimePhase × (Velocity × Sphere) =>
      Ft c.1.1 (c.1.2.1, scatterLeft c.1.2.2 c.2.1 c.2.2) :=
    hFm.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk continuous_scatterLeft_st.measurable))
  have hR : Measurable fun c : SpaceTimePhase × (Velocity × Sphere) =>
      Ft c.1.1 (c.1.2.1, scatterRight c.1.2.2 c.2.1 c.2.2) :=
    hFm.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk continuous_scatterRight_st.measurable))
  exact (continuous_kernel_st.measurable.mul hL).mul hR

/-- The loss integrand of `Ft`, on `SpaceTimePhase × (ℝ³ × S²)`. -/
lemma measurable_lossIntegrand {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable fun c : SpaceTimePhase × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2 * Ft c.1.1 c.1.2 * Ft c.1.1 (c.1.2.1, c.2.1) := by
  have h1 : Measurable fun c : SpaceTimePhase × (Velocity × Sphere) => Ft c.1.1 c.1.2 :=
    hFm.comp (measurable_fst.fst.prodMk measurable_fst.snd)
  have h2 : Measurable fun c : SpaceTimePhase × (Velocity × Sphere) => Ft c.1.1 (c.1.2.1, c.2.1) :=
    hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd.fst))
  exact (continuous_kernel_st.measurable.mul h1).mul h2

theorem measurable_gainK {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (gainK Ft) :=
  (ENNReal.measurable_ofReal.comp (measurable_gainIntegrand hFm)).lintegral_prod_right'

theorem measurable_lossK {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (lossK Ft) :=
  (ENNReal.measurable_ofReal.comp (measurable_lossIntegrand hFm)).lintegral_prod_right'

lemma measurable_relativeDensity {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable fun p : SpaceTimePhase => relativeDensity Ft p.1 p.2 := by
  unfold relativeDensity
  exact hFm.div (ClosureBz.Pieces.measurable_maxwellian.comp measurable_snd.snd)

lemma relativeDensity_nonneg {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (z : Phase) :
    0 ≤ relativeDensity Ft t z :=
  div_nonneg (hF0 t z) (ClosureBz.Pieces.maxwellian_pos _).le

/-! ### Reader C's objects in terms of `Ft` -/

theorem gainQ_eq_gainK {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ)
    (p : ReaderBzC.Xs × ReaderBzC.Vel) :
    ReaderBzC.gainQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
      Ft t (ClosureBz.Torus.liftP p)) t) p = gainK Ft (t, ClosureBz.Torus.liftP p) :=
  ClosureBz.Fiber.gainQ_eq (Ft t) (hF0 t) p.1 p.2

theorem lossQ_eq_lossK {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) :
    ReaderBzC.lossQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
      Ft t (ClosureBz.Torus.liftP p)) t) p = lossK Ft (t, ClosureBz.Torus.liftP p) :=
  ClosureBz.Fiber.lossQ_eq (Ft t) (hF0 t) (hFm.comp measurable_prodMk_left) p.1 p.2

theorem Gof_eq (Ft : Evolution) (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) :
    ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
      Ft t (ClosureBz.Torus.liftP p)) t) p = relativeDensity Ft t (ClosureBz.Torus.liftP p) := by
  unfold ReaderBzC.Gof relativeDensity
  rw [ClosureBz.Pieces.Mx_eq]
  rfl

/-! ### Collision fibers of `Ft` -/

/-- For `T ≥ 0`, a.e. on `boundedTimes T` both collision fibers of the good representative `Ft`
are integrable (the frozen `collision_fibers`, moved from `F` to `Ft`). -/
theorem fibers_Ft {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ p ∂volume.restrict (boundedTimes T),
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 *
          Ft p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) *
          Ft p.1 (p.2.1, scatterRight p.2.2 q.1 q.2))
        ((volume : Measure Velocity).prod sphereArea) ∧
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 * Ft p.1 p.2 * Ft p.1 (p.2.1, q.1))
        ((volume : Measure Velocity).prod sphereArea) := by
  have hgm := measurable_gainIntegrand hFm
  have hlm := measurable_lossIntegrand hFm
  -- finiteness of the two `∫⁻ ‖·‖ₑ` is a measurable condition
  have hP : MeasurableSet {p : SpaceTimePhase |
      (∫⁻ q : Velocity × Sphere, ‖collisionKernel p.2.2 q.1 q.2 *
          Ft p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) *
          Ft p.1 (p.2.1, scatterRight p.2.2 q.1 q.2)‖ₑ
        ∂((volume : Measure Velocity).prod sphereArea)) < ⊤ ∧
      (∫⁻ q : Velocity × Sphere, ‖collisionKernel p.2.2 q.1 q.2 * Ft p.1 p.2 * Ft p.1 (p.2.1, q.1)‖ₑ
        ∂((volume : Measure Velocity).prod sphereArea)) < ⊤} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt (hgm.enorm.lintegral_prod_right') measurable_const
    · exact measurableSet_lt (hlm.enorm.lintegral_prod_right') measurable_const
  have hfin : ∀ᵐ p ∂volume.restrict (boundedTimes T),
      (∫⁻ q : Velocity × Sphere, ‖collisionKernel p.2.2 q.1 q.2 *
          Ft p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) *
          Ft p.1 (p.2.1, scatterRight p.2.2 q.1 q.2)‖ₑ
        ∂((volume : Measure Velocity).prod sphereArea)) < ⊤ ∧
      (∫⁻ q : Velocity × Sphere, ‖collisionKernel p.2.2 q.1 q.2 * Ft p.1 p.2 * Ft p.1 (p.2.1, q.1)‖ₑ
        ∂((volume : Measure Velocity).prod sphereArea)) < ⊤ := by
    rw [restrict_boundedTimes, Measure.ae_prod_iff_ae_ae hP]
    have hF := hA.collision_fibers T hT
    rw [restrict_boundedTimes] at hF
    have hF2 := Measure.ae_ae_of_ae_prod hF
    have hIcc : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), t ∈ Icc 0 T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hF2, hIcc] with t ht htI
    have he := hFe t htI.1
    filter_upwards [ht, ClosureBz.gain_fiber_ae_eq he, ClosureBz.loss_fiber_ae_eq he]
      with z hz hgz hlz
    exact ⟨(hz.1.congr hgz.symm).2, (hz.2.congr hlz.symm).2⟩
  filter_upwards [hfin] with p hp
  exact ⟨⟨(hgm.comp measurable_prodMk_left).aestronglyMeasurable, hp.1⟩,
    ⟨(hlm.comp measurable_prodMk_left).aestronglyMeasurable, hp.2⟩⟩

/-- Slice-wise identification: for a.e. time in `[0, T]` and a.e. phase point, `gainK Ft` is
`ofReal` of the frozen gain of `F`, and `relativeDensity Ft = relativeDensity F`. -/
theorem slices_Ft {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), ∀ᵐ z ∂(volume : Measure Phase),
      gainK Ft (t, z) = ENNReal.ofReal (gain (F t) z.1 z.2) ∧
      lossK Ft (t, z) = ENNReal.ofReal (loss (F t) z.1 z.2) ∧
      relativeDensity Ft t z = relativeDensity F t z := by
  have hfib := fibers_Ft hA hFm hFe T hT
  rw [restrict_boundedTimes] at hfib
  have hIcc : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.ae_ae_of_ae_prod hfib, hIcc] with t ht htI
  have he := hFe t htI.1
  filter_upwards [ht, ClosureBz.gain_ae_eq he, ClosureBz.loss_ae_eq he, he] with z hz hg hl hfz
  refine ⟨?_, ?_, ?_⟩
  · rw [← hg]
    exact (ClosureBz.Fiber.ofReal_gain (Ft t) (hF0 t) z.1 z.2 hz.1).symm
  · rw [← hl]
    exact (ClosureBz.Fiber.ofReal_loss (Ft t) (hF0 t) z.1 z.2 hz.2).symm
  · unfold relativeDensity
    rw [hfz]

/-! ### Transport to reader C -/

lemma lintegral_reader_eq {T : ℝ} {K : SpaceTimePhase → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ q, K (q.1, ClosureBz.Torus.liftP q.2) ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) =
      ∫⁻ p in boundedTimes T, K p :=
  (ClosureBz.Torus.measurePreserving_liftST_Icc T).lintegral_comp hK

lemma ofReal_div_one_add {a r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (a / (1 + r)) = ENNReal.ofReal a / (1 + ENNReal.ofReal r) := by
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_add zero_le_one hr,
    ENNReal.ofReal_one]

/-! ### Target 1: reader C's `IsAdmissible` conjunct (ii) on `Q^±/(1+G)` -/

theorem collision_integrable {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ T : ℝ, 0 ≤ T →
      (∫⁻ q, ReaderBzC.gainQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (ClosureBz.Torus.liftP p)) q.1) q.2 /
          (1 + ENNReal.ofReal (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (ClosureBz.Torus.liftP p)) q.1) q.2))
          ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
      (∫⁻ q, ReaderBzC.lossQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (ClosureBz.Torus.liftP p)) q.1) q.2 /
          (1 + ENNReal.ofReal (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (ClosureBz.Torus.liftP p)) q.1) q.2))
          ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) := by
  intro T hT
  have hrd := measurable_relativeDensity hFm
  have hsl := slices_Ft hA hFm hF0 hFe T hT
  constructor
  · simp_rw [gainQ_eq_gainK hF0, Gof_eq]
    rw [lintegral_reader_eq (K := fun p => gainK Ft p / (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2)))
      ((measurable_gainK hFm).div (measurable_const.add hrd.ennreal_ofReal))]
    refine lintegral_lt_top_of_slices
      ((measurable_gainK hFm).div (measurable_const.add hrd.ennreal_ofReal))
      (hA.gain_integrable T hT) ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    rw [hz.1, ← hz.2.2, ofReal_div_one_add (relativeDensity_nonneg hF0 t z)]
  · simp_rw [lossQ_eq_lossK hFm hF0, Gof_eq]
    rw [lintegral_reader_eq (K := fun p => lossK Ft p / (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2)))
      ((measurable_lossK hFm).div (measurable_const.add hrd.ennreal_ofReal))]
    refine lintegral_lt_top_of_slices
      ((measurable_lossK hFm).div (measurable_const.add hrd.ennreal_ofReal))
      (hA.loss_integrable T hT) ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    rw [hz.2.1, ← hz.2.2, ofReal_div_one_add (relativeDensity_nonneg hF0 t z)]

/-! ### Target 2: the early-interval gain and loss conjuncts of `reading_main` -/

theorem early {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (T : ℝ) (hS : StrongEarly T F) :
    (∫⁻ q, ReaderBzC.gainQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
        Ft t (ClosureBz.Torus.liftP p)) q.1) q.2
      ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
    (∫⁻ q, ReaderBzC.lossQ ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
        Ft t (ClosureBz.Torus.liftP p)) q.1) q.2
      ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) := by
  have hT : 0 ≤ T := hS.positive_time.le
  have hsl := slices_Ft hA hFm hF0 hFe T hT
  constructor
  · simp_rw [gainQ_eq_gainK hF0]
    rw [lintegral_reader_eq (K := gainK Ft) (measurable_gainK hFm)]
    refine lintegral_lt_top_of_slices (measurable_gainK hFm) hS.gain_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.1
  · simp_rw [lossQ_eq_lossK hFm hF0]
    rw [lintegral_reader_eq (K := lossK Ft) (measurable_lossK hFm)]
    refine lintegral_lt_top_of_slices (measurable_lossK hFm) hS.loss_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.2.1

end ClosureBz.CollA

#print axioms ClosureBz.CollA.restrict_boundedTimes
#print axioms ClosureBz.CollA.lintegral_lt_top_of_slices
#print axioms ClosureBz.CollA.measurable_gainK
#print axioms ClosureBz.CollA.measurable_lossK
#print axioms ClosureBz.CollA.gainQ_eq_gainK
#print axioms ClosureBz.CollA.lossQ_eq_lossK
#print axioms ClosureBz.CollA.Gof_eq
#print axioms ClosureBz.CollA.fibers_Ft
#print axioms ClosureBz.CollA.slices_Ft
#print axioms ClosureBz.CollA.collision_integrable
#print axioms ClosureBz.CollA.early
