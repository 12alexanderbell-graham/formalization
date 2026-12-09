import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BTorus
import Closure.BTest
import Closure.BPieces
import Closure.BCollA
import Closure.B2Coll
import Closure.ARenorm

/-!
# W22 `DB2Coll` (run 2026-12-09T1828Z, wave 6): the frozen collision clauses from reader B2

For a reader-B2 solution `ReaderBzB2.Admissible F₀ FB`, the descended frozen evolution
`Fd FB t z = FB t (repX z.1, z.2)` satisfies, verbatim,
* `collision_fibers` : the `AdmissibleGlobal` field `collision_fibers`;
* `gain_integrable`, `loss_integrable` : the `AdmissibleGlobal` fields of the same names;
and, from `ReaderBzB2.GainLossInt FB T`,
* `early_gain_integrable`, `early_loss_integrable` : the `StrongEarly T` fields `gain_integrable`
  and `loss_integrable`.

Route (template `DColl`): for `t ≥ 0`, periodicity gives `Fd FB t (liftP p) = FB t p`, so reader
B2's `Q^±(sl FB t x)(v)` is the frozen `ℝ≥0∞` gain/loss `CollA.gainK (Fd FB)`, `CollA.lossK (Fd FB)`
at `(t, liftP (x, v))`, and B2's weight `ofReal (1/(1+G))` is `1/(1 + ofReal (relativeDensity …))`.
The finite `∫⁻` of B2's clause (ii) (resp. `GainLossInt`) on `vol|[0,T] ⊗ Ωμ` transports by
`measurePreserving_liftST_Icc` to a finite `∫⁻` on `boundedTimes T`. This gives finiteness a.e. (the
fibers) and integrability of the `toReal`, which is the frozen gain/loss (`Qplus_toReal`,
`Qminus_toReal`).
-/

noncomputable section

namespace ClosureBz.DB2Coll

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

/-! ### The descended objects -/

/-- The frozen evolution descended from reader B2's `FB`. -/
abbrev Fd (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)

/-- The frozen datum descended from reader B2's `F₀`. -/
abbrev f0d (F₀ : ReaderBzB2.Ph → ℝ) : Density :=
  fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)

variable {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}

theorem Fd_lift (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Fd FB t (ClosureBz.Torus.liftP p) = FB t p :=
  ClosureBz.Test.periodic_repX (φ := fun _ x v => FB t (x, v))
    (fun _ y v i => congrFun (hAd.2.2.1 t ht y i) v) 0 p.1 p.2

theorem f0d_lift (hD : ReaderBzB2.DatumOK F₀) (p : ReaderBzB2.Ph) :
    f0d F₀ (ClosureBz.Torus.liftP p) = F₀ p :=
  ClosureBz.Test.periodic_repX (φ := fun _ x v => F₀ (x, v))
    (fun _ y v i => congrFun (hD.2.2.1 y i) v) 0 p.1 p.2

theorem measurable_Fd (hAd : ReaderBzB2.Admissible F₀ FB) :
    Measurable (Function.uncurry (Fd FB)) :=
  hAd.1.comp (measurable_fst.prodMk
    ((ClosureBz.Torus.measurable_repX.comp measurable_snd.fst).prodMk measurable_snd.snd))

theorem measurable_Fd_slice (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) :
    Measurable (Fd FB t) :=
  (measurable_Fd hAd).comp measurable_prodMk_left

theorem Fd_nonneg (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    0 ≤ Fd FB t z :=
  hAd.2.1 t ht _

theorem relativeDensity_nonneg (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t)
    (z : Phase) : 0 ≤ relativeDensity (Fd FB) t z :=
  div_nonneg (Fd_nonneg hAd ht z) (ClosureBz.Pieces.maxwellian_pos _).le

/-! ### Reader B2's collision objects in terms of `Fd` -/

theorem sl_eq (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (x : ReaderBzB2.Sp) :
    ReaderBzB2.sl FB t x = fun w => Fd FB t (ClosureBz.Torus.liftP (x, w)) :=
  funext fun w => (Fd_lift hAd ht (x, w)).symm

theorem Qplus_eq (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (x : ReaderBzB2.Sp)
    (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qplus (ReaderBzB2.sl FB t x) v =
      ClosureBz.CollA.gainK (Fd FB) (t, ClosureBz.Torus.liftP (x, v)) := by
  rw [sl_eq hAd ht x]
  rfl

theorem Qminus_eq (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (x : ReaderBzB2.Sp)
    (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qminus (ReaderBzB2.sl FB t x) v =
      ClosureBz.CollA.lossK (Fd FB) (t, ClosureBz.Torus.liftP (x, v)) := by
  rw [sl_eq hAd ht x]
  exact ClosureBz.ARenorm.Qminus_eq (Fd_nonneg hAd ht) (measurable_Fd_slice hAd t)
    (ClosureBz.Torus.piX x) v

theorem weight_eq (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (x : ReaderBzB2.Sp)
    (v : ReaderBzB2.Vel) (Q : ℝ≥0∞) :
    Q * ENNReal.ofReal (1 / (1 + FB t (x, v) / ReaderBzB2.M v)) =
      Q / (1 + ENNReal.ofReal (relativeDensity (Fd FB) t (ClosureBz.Torus.liftP (x, v)))) := by
  have hG := relativeDensity_nonneg hAd ht (ClosureBz.Torus.liftP (x, v))
  have h : FB t (x, v) / ReaderBzB2.M v =
      relativeDensity (Fd FB) t (ClosureBz.Torus.liftP (x, v)) := by
    rw [← Fd_lift hAd ht (x, v)]
    rfl
  rw [h, ClosureBz.CollA.ofReal_div_one_add hG, ENNReal.ofReal_one, one_div, div_eq_mul_inv]

theorem gainK_toReal (hAd : ReaderBzB2.Admissible F₀ FB) {p : SpaceTimePhase} (hp : 0 ≤ p.1) :
    (ClosureBz.CollA.gainK (Fd FB) p).toReal = gain (Fd FB p.1) p.2.1 p.2.2 :=
  ClosureBz.ARenorm.Qplus_toReal (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2

theorem lossK_toReal (hAd : ReaderBzB2.Admissible F₀ FB) {p : SpaceTimePhase} (hp : 0 ≤ p.1) :
    (ClosureBz.CollA.lossK (Fd FB) p).toReal = loss (Fd FB p.1) p.2.1 p.2.2 := by
  rw [← ClosureBz.ARenorm.Qminus_toReal (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2,
    ClosureBz.ARenorm.Qminus_eq (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2]
  rfl

/-! ### Transport of `∫⁻` from reader B2's space-time to `boundedTimes T` -/

theorem measurableSet_boundedTimes (T : ℝ) : MeasurableSet (boundedTimes T) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem lintegral_transport {T : ℝ} {K : SpaceTimePhase → ℝ≥0∞} (hK : Measurable K)
    {J : ℝ × ReaderBzB2.Ph → ℝ≥0∞}
    (hJ : ∀ q : ℝ × ReaderBzB2.Ph, 0 ≤ q.1 → J q = K (q.1, ClosureBz.Torus.liftP q.2)) :
    ∫⁻ q, J q ∂((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ) = ∫⁻ p in boundedTimes T, K p := by
  have hae : ∀ᵐ q ∂((volume.restrict (Icc (0 : ℝ) T)).prod ReaderBzC.μΩ), q.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  rw [ClosureBz.B2Coll.Ωμ_eq, lintegral_congr_ae (hae.mono fun q hq => hJ q hq.1)]
  exact ClosureBz.CollA.lintegral_reader_eq hK

/-- The weighted gain kernel. -/
def gainW (FB : ℝ → ReaderBzB2.Ph → ℝ) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ClosureBz.CollA.gainK (Fd FB) p / (1 + ENNReal.ofReal (relativeDensity (Fd FB) p.1 p.2))

/-- The weighted loss kernel. -/
def lossW (FB : ℝ → ReaderBzB2.Ph → ℝ) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ClosureBz.CollA.lossK (Fd FB) p / (1 + ENNReal.ofReal (relativeDensity (Fd FB) p.1 p.2))

theorem measurable_gainW (hAd : ReaderBzB2.Admissible F₀ FB) : Measurable (gainW FB) :=
  (ClosureBz.CollA.measurable_gainK (measurable_Fd hAd)).div
    (measurable_const.add (ClosureBz.CollA.measurable_relativeDensity (measurable_Fd hAd)).ennreal_ofReal)

theorem measurable_lossW (hAd : ReaderBzB2.Admissible F₀ FB) : Measurable (lossW FB) :=
  (ClosureBz.CollA.measurable_lossK (measurable_Fd hAd)).div
    (measurable_const.add (ClosureBz.CollA.measurable_relativeDensity (measurable_Fd hAd)).ennreal_ofReal)

theorem gainW_finite (hAd : ReaderBzB2.Admissible F₀ FB) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ p in boundedTimes T, gainW FB p < ⊤ := by
  have h := (hAd.2.2.2.2.2.2.2.1 T hT).2.1
  rwa [lintegral_transport (measurable_gainW hAd) (K := gainW FB) fun q hq => by
    show ReaderBzB2.Qplus (ReaderBzB2.sl FB q.1 q.2.1) q.2.2 *
      ENNReal.ofReal (1 / (1 + FB q.1 (q.2.1, q.2.2) / ReaderBzB2.M q.2.2)) = _
    rw [Qplus_eq hAd hq, weight_eq hAd hq]; rfl] at h

theorem lossW_finite (hAd : ReaderBzB2.Admissible F₀ FB) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ p in boundedTimes T, lossW FB p < ⊤ := by
  have h := (hAd.2.2.2.2.2.2.2.1 T hT).2.2.2
  rwa [lintegral_transport (measurable_lossW hAd) (K := lossW FB) fun q hq => by
    show ReaderBzB2.Qminus (ReaderBzB2.sl FB q.1 q.2.1) q.2.2 *
      ENNReal.ofReal (1 / (1 + FB q.1 (q.2.1, q.2.2) / ReaderBzB2.M q.2.2)) = _
    rw [Qminus_eq hAd hq, weight_eq hAd hq]; rfl] at h

theorem lt_top_of_div_lt_top {a r : ℝ≥0∞} (hr : r ≠ ⊤) (h : a / r < ⊤) : a < ⊤ := by
  by_contra ha
  rw [not_lt_top_iff] at ha
  exact (ENNReal.div_eq_top.mpr (Or.inr ⟨ha, hr⟩) ▸ h).ne rfl

/-! ### Target 1: `collision_fibers` -/

theorem collision_fibers (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ T : ℝ, 0 ≤ T → ∀ᵐ p ∂volume.restrict (boundedTimes T),
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 *
          Fd FB p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) *
          Fd FB p.1 (p.2.1, scatterRight p.2.2 q.1 q.2))
        ((volume : Measure Velocity).prod sphereArea) ∧
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 * Fd FB p.1 p.2 * Fd FB p.1 (p.2.1, q.1))
        ((volume : Measure Velocity).prod sphereArea) := by
  intro T hT
  have hg := ae_lt_top (measurable_gainW hAd) (gainW_finite hAd hT).ne
  have hl := ae_lt_top (measurable_lossW hAd) (lossW_finite hAd hT).ne
  filter_upwards [hg, hl, ae_restrict_mem (measurableSet_boundedTimes T)] with p hpg hpl hpT
  have h0 : 0 ≤ p.1 := hpT.1.1
  have hr : (1 + ENNReal.ofReal (relativeDensity (Fd FB) p.1 p.2)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hg' : ClosureBz.CollA.gainK (Fd FB) p < ⊤ := lt_top_of_div_lt_top hr hpg
  have hl' : ClosureBz.CollA.lossK (Fd FB) p < ⊤ := lt_top_of_div_lt_top hr hpl
  constructor
  · refine ⟨((ClosureBz.CollA.measurable_gainIntegrand (measurable_Fd hAd)).comp
      measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => ?_)).2 hg'
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Fd_nonneg hAd h0 _)) (Fd_nonneg hAd h0 _)
  · refine ⟨((ClosureBz.CollA.measurable_lossIntegrand (measurable_Fd hAd)).comp
      measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => ?_)).2 hl'
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Fd_nonneg hAd h0 _)) (Fd_nonneg hAd h0 _)

/-! ### Targets 2 and 3: `gain_integrable`, `loss_integrable` -/

theorem toReal_weighted {a : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    (a / (1 + ENNReal.ofReal r)).toReal = a.toReal / (1 + r) := by
  rw [ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_one]

theorem gain_integrable (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun p : SpaceTimePhase => gain (Fd FB p.1) p.2.1 p.2.2 /
        (1 + relativeDensity (Fd FB) p.1 p.2)) (boundedTimes T) := by
  intro T hT
  have hI : Integrable (fun p => (gainW FB p).toReal) (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_gainW hAd).aemeasurable
      (gainW_finite hAd hT).ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  have h0 : 0 ≤ p.1 := hp.1.1
  rw [gainW, toReal_weighted (relativeDensity_nonneg hAd h0 _), gainK_toReal hAd h0]

theorem loss_integrable (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun p : SpaceTimePhase => loss (Fd FB p.1) p.2.1 p.2.2 /
        (1 + relativeDensity (Fd FB) p.1 p.2)) (boundedTimes T) := by
  intro T hT
  have hI : Integrable (fun p => (lossW FB p).toReal) (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_lossW hAd).aemeasurable
      (lossW_finite hAd hT).ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  have h0 : 0 ≤ p.1 := hp.1.1
  rw [lossW, toReal_weighted (relativeDensity_nonneg hAd h0 _), lossK_toReal hAd h0]

/-! ### Targets 4 and 5: the `StrongEarly` fields from `GainLossInt` -/

theorem early_gain_integrable (hAd : ReaderBzB2.Admissible F₀ FB) {T : ℝ}
    (hGL : ReaderBzB2.GainLossInt FB T) :
    IntegrableOn (fun p : SpaceTimePhase => gain (Fd FB p.1) p.2.1 p.2.2) (boundedTimes T) := by
  have hm := ClosureBz.CollA.measurable_gainK (measurable_Fd hAd)
  have h : (∫⁻ p, ReaderBzB2.Qplus (ReaderBzB2.sl FB p.1 p.2.1) p.2.2
      ∂((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ)) < ⊤ := hGL.2.1
  rw [lintegral_transport hm (K := ClosureBz.CollA.gainK (Fd FB)) fun q hq => by
    rw [Qplus_eq hAd hq]] at h
  have hI : Integrable (fun p => (ClosureBz.CollA.gainK (Fd FB) p).toReal)
      (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  exact gainK_toReal hAd hp.1.1

theorem early_loss_integrable (hAd : ReaderBzB2.Admissible F₀ FB) {T : ℝ}
    (hGL : ReaderBzB2.GainLossInt FB T) :
    IntegrableOn (fun p : SpaceTimePhase => loss (Fd FB p.1) p.2.1 p.2.2) (boundedTimes T) := by
  have hm := ClosureBz.CollA.measurable_lossK (measurable_Fd hAd)
  have h : (∫⁻ p, ReaderBzB2.Qminus (ReaderBzB2.sl FB p.1 p.2.1) p.2.2
      ∂((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ)) < ⊤ := hGL.2.2.2
  rw [lintegral_transport hm (K := ClosureBz.CollA.lossK (Fd FB)) fun q hq => by
    rw [Qminus_eq hAd hq]] at h
  have hI : Integrable (fun p => (ClosureBz.CollA.lossK (Fd FB) p).toReal)
      (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  exact lossK_toReal hAd hp.1.1

end ClosureBz.DB2Coll

#print axioms ClosureBz.DB2Coll.Fd_lift
#print axioms ClosureBz.DB2Coll.f0d_lift
#print axioms ClosureBz.DB2Coll.collision_fibers
#print axioms ClosureBz.DB2Coll.gain_integrable
#print axioms ClosureBz.DB2Coll.loss_integrable
#print axioms ClosureBz.DB2Coll.early_gain_integrable
#print axioms ClosureBz.DB2Coll.early_loss_integrable
