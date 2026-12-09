import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.ATorus
import Closure.ARenorm
import Closure.ACollA
import Closure.BCollA

/-!
# W14 `DColl` (run 2026-12-09T1828Z, wave 4): the frozen collision clauses from reader A

For a reader-A solution `ReaderBzA.Admissible F₀ FA`, the descended frozen evolution
`Fd FA t z = FA t (torusRepresentative z.1) z.2` satisfies, verbatim,
* `collision_fibers` : the `AdmissibleGlobal` field `collision_fibers`;
* `gain_integrable`, `loss_integrable` : the `AdmissibleGlobal` fields of the same names;
and, from `ReaderBzA.GainLossIntegrable FA T`,
* `early_gain_integrable`, `early_loss_integrable` : the `StrongEarly T` fields `gain_integrable`
  and `loss_integrable`.

Route: reader A's `Q^±(FA t x)(v)` is the frozen `ℝ≥0∞` gain/loss `CollA.gainK (Fd FA)`,
`CollA.lossK (Fd FA)` at `(t, liftA (x, v))` for `t ≥ 0` (periodicity); the finite `∫⁻` of
reader A's clause (ii) (resp. `GainLossIntegrable`) on `μST (Icc 0 T)` transports by
`measurePreserving_liftAST` to a finite `∫⁻` on `boundedTimes T`. This gives finiteness a.e. (the
fibers) and integrability of the `toReal`, which is the frozen gain/loss (`Qplus_toReal`,
`Qminus_toReal`).
-/

noncomputable section

namespace ClosureBz.DColl

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

/-! ### The descended objects -/

/-- The frozen evolution descended from reader A's `FA`. -/
abbrev Fd (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2

/-- The frozen datum descended from reader A's `F₀`. -/
abbrev f0d (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) : Density :=
  fun (z : Phase) => F₀ (torusRepresentative z.1) z.2

variable {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}

theorem Fd_proj (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    Fd FA t (torusProjection x, v) = FA t x v :=
  ClosureBz.ARenorm.periodic_rep (g := fun x => FA t x v) (hAd.2.2.1 t ht v) x

theorem f0d_proj (hD : ReaderBzA.AdmissibleDatum F₀) (x v : ReaderBzA.E) :
    f0d F₀ (torusProjection x, v) = F₀ x v :=
  ClosureBz.ARenorm.periodic_rep (g := fun x => F₀ x v) (hD.2.2.1 v) x

theorem measurable_Fd (hAd : ReaderBzA.Admissible F₀ FA) :
    Measurable (Function.uncurry (Fd FA)) :=
  hAd.1.comp (measurable_fst.prodMk
    ((ClosureBz.ATorus.measurable_reprA.comp measurable_snd.fst).prodMk measurable_snd.snd))

theorem measurable_Fd_slice (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) :
    Measurable (Fd FA t) :=
  (measurable_Fd hAd).comp measurable_prodMk_left

theorem Fd_nonneg (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    0 ≤ Fd FA t z :=
  hAd.2.1 t ht _ _

/-! ### Reader A's collision objects in terms of `Fd` -/

theorem slice_eq (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x : ReaderBzA.E) :
    FA t x = fun w => Fd FA t (torusProjection x, w) :=
  funext fun w => (Fd_proj hAd ht x w).symm

theorem Qplus_eq (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    ReaderBzA.Qplus (FA t x) v = ClosureBz.CollA.gainK (Fd FA) (t, ClosureBz.ATorus.liftA (x, v)) := by
  rw [slice_eq hAd ht x]
  rfl

theorem Qminus_eq (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    ReaderBzA.Qminus (FA t x) v =
      ClosureBz.CollA.lossK (Fd FA) (t, ClosureBz.ATorus.liftA (x, v)) := by
  rw [slice_eq hAd ht x]
  exact ClosureBz.ARenorm.Qminus_eq (Fd_nonneg hAd ht) (measurable_Fd_slice hAd t) _ v

theorem relativeDensity_nonneg (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t)
    (z : Phase) : 0 ≤ relativeDensity (Fd FA) t z :=
  div_nonneg (Fd_nonneg hAd ht z) (ClosureBz.Pieces.maxwellian_pos _).le

theorem den_eq (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    ENNReal.ofReal (1 + ReaderBzA.G (FA t x) v) =
      1 + ENNReal.ofReal (relativeDensity (Fd FA) t (ClosureBz.ATorus.liftA (x, v))) := by
  have hG : ReaderBzA.G (FA t x) v = relativeDensity (Fd FA) t (ClosureBz.ATorus.liftA (x, v)) := by
    show FA t x v / ReaderBzA.M v = Fd FA t (torusProjection x, v) / maxwellian v
    rw [Fd_proj hAd ht, ClosureBz.ACollA.M_eq]
  rw [hG, ENNReal.ofReal_add zero_le_one (relativeDensity_nonneg hAd ht _), ENNReal.ofReal_one]

theorem gainK_toReal (hAd : ReaderBzA.Admissible F₀ FA) {p : SpaceTimePhase} (hp : 0 ≤ p.1) :
    (ClosureBz.CollA.gainK (Fd FA) p).toReal = gain (Fd FA p.1) p.2.1 p.2.2 :=
  ClosureBz.ARenorm.Qplus_toReal (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2

theorem lossK_toReal (hAd : ReaderBzA.Admissible F₀ FA) {p : SpaceTimePhase} (hp : 0 ≤ p.1) :
    (ClosureBz.CollA.lossK (Fd FA) p).toReal = loss (Fd FA p.1) p.2.1 p.2.2 := by
  rw [← ClosureBz.ARenorm.Qminus_toReal (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2,
    ClosureBz.ARenorm.Qminus_eq (Fd_nonneg hAd hp) (measurable_Fd_slice hAd p.1) p.2.1 p.2.2]
  rfl

/-! ### Transport of `∫⁻` from reader A's space-time to `boundedTimes T` -/

theorem measurableSet_boundedTimes (T : ℝ) : MeasurableSet (boundedTimes T) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem lintegral_transport {T : ℝ} {K : SpaceTimePhase → ℝ≥0∞} (hK : Measurable K)
    {J : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ≥0∞}
    (hJ : ∀ q : ℝ × (ReaderBzA.E × ReaderBzA.E), 0 ≤ q.1 →
      J q = K (q.1, ClosureBz.ATorus.liftA q.2)) :
    ∫⁻ q, J q ∂(ReaderBzA.μST (Icc 0 T)) = ∫⁻ p in boundedTimes T, K p := by
  have hae : ∀ᵐ q ∂(ReaderBzA.μST (Icc 0 T)), q.1 ∈ Icc 0 T := by
    unfold ReaderBzA.μST
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  rw [lintegral_congr_ae (hae.mono fun q hq => hJ q hq.1),
    (ClosureBz.ATorus.measurePreserving_liftAST (Icc 0 T)).lintegral_comp hK,
    ← ClosureBz.CollA.restrict_boundedTimes]

/-- The weighted gain kernel. -/
def gainW (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ClosureBz.CollA.gainK (Fd FA) p / (1 + ENNReal.ofReal (relativeDensity (Fd FA) p.1 p.2))

/-- The weighted loss kernel. -/
def lossW (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) (p : SpaceTimePhase) : ℝ≥0∞ :=
  ClosureBz.CollA.lossK (Fd FA) p / (1 + ENNReal.ofReal (relativeDensity (Fd FA) p.1 p.2))

theorem measurable_gainW (hAd : ReaderBzA.Admissible F₀ FA) : Measurable (gainW FA) :=
  (ClosureBz.CollA.measurable_gainK (measurable_Fd hAd)).div
    (measurable_const.add (ClosureBz.CollA.measurable_relativeDensity (measurable_Fd hAd)).ennreal_ofReal)

theorem measurable_lossW (hAd : ReaderBzA.Admissible F₀ FA) : Measurable (lossW FA) :=
  (ClosureBz.CollA.measurable_lossK (measurable_Fd hAd)).div
    (measurable_const.add (ClosureBz.CollA.measurable_relativeDensity (measurable_Fd hAd)).ennreal_ofReal)

theorem gainW_finite (hAd : ReaderBzA.Admissible F₀ FA) (T : ℝ) :
    ∫⁻ p in boundedTimes T, gainW FA p < ⊤ := by
  have h := (hAd.2.2.2.2.1.1 T).1.2
  rwa [lintegral_transport (measurable_gainW hAd) (K := gainW FA) fun q hq => by
    rw [Qplus_eq hAd hq, den_eq hAd hq]; rfl] at h

theorem lossW_finite (hAd : ReaderBzA.Admissible F₀ FA) (T : ℝ) :
    ∫⁻ p in boundedTimes T, lossW FA p < ⊤ := by
  have h := (hAd.2.2.2.2.1.1 T).2.2
  rwa [lintegral_transport (measurable_lossW hAd) (K := lossW FA) fun q hq => by
    rw [Qminus_eq hAd hq, den_eq hAd hq]; rfl] at h

theorem lt_top_of_div_lt_top {a r : ℝ≥0∞} (hr : r ≠ ⊤) (h : a / r < ⊤) : a < ⊤ := by
  by_contra ha
  rw [not_lt_top_iff] at ha
  exact (ENNReal.div_eq_top.mpr (Or.inr ⟨ha, hr⟩) ▸ h).ne rfl

/-! ### Target 1: `collision_fibers` -/

theorem collision_fibers (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ T : ℝ, 0 ≤ T → ∀ᵐ p ∂volume.restrict (boundedTimes T),
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 *
          Fd FA p.1 (p.2.1, scatterLeft p.2.2 q.1 q.2) *
          Fd FA p.1 (p.2.1, scatterRight p.2.2 q.1 q.2))
        ((volume : Measure Velocity).prod sphereArea) ∧
      Integrable (fun q : Velocity × Sphere =>
        collisionKernel p.2.2 q.1 q.2 * Fd FA p.1 p.2 * Fd FA p.1 (p.2.1, q.1))
        ((volume : Measure Velocity).prod sphereArea) := by
  intro T _
  have hg := ae_lt_top (measurable_gainW hAd) (gainW_finite hAd T).ne
  have hl := ae_lt_top (measurable_lossW hAd) (lossW_finite hAd T).ne
  filter_upwards [hg, hl, ae_restrict_mem (measurableSet_boundedTimes T)] with p hpg hpl hpT
  have h0 : 0 ≤ p.1 := hpT.1.1
  have hr : (1 + ENNReal.ofReal (relativeDensity (Fd FA) p.1 p.2)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hg' : ClosureBz.CollA.gainK (Fd FA) p < ⊤ := lt_top_of_div_lt_top hr hpg
  have hl' : ClosureBz.CollA.lossK (Fd FA) p < ⊤ := lt_top_of_div_lt_top hr hpl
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

theorem gain_integrable (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun p : SpaceTimePhase => gain (Fd FA p.1) p.2.1 p.2.2 /
        (1 + relativeDensity (Fd FA) p.1 p.2)) (boundedTimes T) := by
  intro T _
  have hI : Integrable (fun p => (gainW FA p).toReal) (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_gainW hAd).aemeasurable
      (gainW_finite hAd T).ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  have h0 : 0 ≤ p.1 := hp.1.1
  rw [gainW, toReal_weighted (relativeDensity_nonneg hAd h0 _), gainK_toReal hAd h0]

theorem loss_integrable (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ T : ℝ, 0 ≤ T → IntegrableOn
      (fun p : SpaceTimePhase => loss (Fd FA p.1) p.2.1 p.2.2 /
        (1 + relativeDensity (Fd FA) p.1 p.2)) (boundedTimes T) := by
  intro T _
  have hI : Integrable (fun p => (lossW FA p).toReal) (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_lossW hAd).aemeasurable
      (lossW_finite hAd T).ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  have h0 : 0 ≤ p.1 := hp.1.1
  rw [lossW, toReal_weighted (relativeDensity_nonneg hAd h0 _), lossK_toReal hAd h0]

/-! ### Targets 4 and 5: the `StrongEarly` fields from `GainLossIntegrable` -/

theorem early_gain_integrable (hAd : ReaderBzA.Admissible F₀ FA) {T : ℝ}
    (hGL : ReaderBzA.GainLossIntegrable FA T) :
    IntegrableOn (fun p : SpaceTimePhase => gain (Fd FA p.1) p.2.1 p.2.2) (boundedTimes T) := by
  have hm := ClosureBz.CollA.measurable_gainK (measurable_Fd hAd)
  have h := hGL.1.2
  rw [lintegral_transport hm (K := ClosureBz.CollA.gainK (Fd FA)) fun q hq => by
    rw [Qplus_eq hAd hq]] at h
  have hI : Integrable (fun p => (ClosureBz.CollA.gainK (Fd FA) p).toReal)
      (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  exact gainK_toReal hAd hp.1.1

theorem early_loss_integrable (hAd : ReaderBzA.Admissible F₀ FA) {T : ℝ}
    (hGL : ReaderBzA.GainLossIntegrable FA T) :
    IntegrableOn (fun p : SpaceTimePhase => loss (Fd FA p.1) p.2.1 p.2.2) (boundedTimes T) := by
  have hm := ClosureBz.CollA.measurable_lossK (measurable_Fd hAd)
  have h := hGL.2.2
  rw [lintegral_transport hm (K := ClosureBz.CollA.lossK (Fd FA)) fun q hq => by
    rw [Qminus_eq hAd hq]] at h
  have hI : Integrable (fun p => (ClosureBz.CollA.lossK (Fd FA) p).toReal)
      (volume.restrict (boundedTimes T)) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boundedTimes T)] with p hp
  exact lossK_toReal hAd hp.1.1

end ClosureBz.DColl

#print axioms ClosureBz.DColl.Fd_proj
#print axioms ClosureBz.DColl.f0d_proj
#print axioms ClosureBz.DColl.collision_fibers
#print axioms ClosureBz.DColl.gain_integrable
#print axioms ClosureBz.DColl.loss_integrable
#print axioms ClosureBz.DColl.early_gain_integrable
#print axioms ClosureBz.DColl.early_loss_integrable
