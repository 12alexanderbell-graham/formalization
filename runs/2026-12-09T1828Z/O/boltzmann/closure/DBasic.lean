import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.ATorus
import Closure.ARenorm

/-! W13a `DBasic` (run 2026-12-09T1828Z, wave 4): reader A ⇒ frozen′, the basic fields.
From a reader-A datum `F₀` and solution `FA`, the descended frozen objects
`Fd FA = fun t z => FA t (torusRepresentative z.1) z.2` and
`f0d F₀ = fun z => F₀ (torusRepresentative z.1) z.2` satisfy: the datum clauses
(`FiniteEntropyDatum f0d ∧ BoundedVelocitySupport f0d`), and the `AdmissibleGlobal` fields
`datum`, `spacetime_measurable`, `finite_each_time`, `initial`, `weak_continuity`,
`uniform_moment`, each stated verbatim. -/

noncomputable section

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.DBasic

open ClosureBz.ATorus

/-- The descended frozen evolution; unfolds to the brief's lambda by `rfl`. -/
abbrev Fd (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2

/-- The descended frozen datum; unfolds to the brief's lambda by `rfl`. -/
abbrev f0d (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) : Density :=
  fun (z : Phase) => F₀ (torusRepresentative z.1) z.2

example (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) :
    Fd FA = fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2 := rfl
example (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) :
    f0d F₀ = fun (z : Phase) => F₀ (torusRepresentative z.1) z.2 := rfl

variable {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}

/-! ### Periodicity: the descended objects at projected points -/

theorem Fd_proj (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    Fd FA t (torusProjection x, v) = FA t x v :=
  ClosureBz.ARenorm.periodic_rep (hAd.2.2.1 t ht v) x

theorem f0d_proj (hD : ReaderBzA.AdmissibleDatum F₀) (x v : ReaderBzA.E) :
    f0d F₀ (torusProjection x, v) = F₀ x v :=
  ClosureBz.ARenorm.periodic_rep (hD.2.2.1 v) x

/-! ### General transport lemmas for `g ↦ fun z => g (torusRepresentative z.1) z.2` -/

/-- The descended density of `g`. -/
abbrev desc (g : ReaderBzA.E → ReaderBzA.E → ℝ) : Density :=
  fun z => g (torusRepresentative z.1) z.2

theorem measurable_desc {g : ReaderBzA.E → ReaderBzA.E → ℝ}
    (hm : Measurable (fun p : ReaderBzA.E × ReaderBzA.E => g p.1 p.2)) :
    Measurable (desc g) :=
  hm.comp measurable_lowerA

theorem measurable_entropyMoment {f : Density} (hf : Measurable f) :
    Measurable (entropyMoment f) := by
  unfold entropyMoment
  exact hf.mul ((measurable_const.add (measurable_snd.norm.pow_const 2)).add
    (Real.measurable_log.comp hf).abs)

theorem entropyMoment_nonneg {f : Density} {z : Phase} (hz : 0 ≤ f z) :
    0 ≤ entropyMoment f z := by
  unfold entropyMoment
  positivity

theorem lintegral_moment_desc (g : ReaderBzA.E → ReaderBzA.E → ℝ) :
    ∫⁻ z, ENNReal.ofReal (entropyMoment (desc g) z) = ReaderBzA.massEnergyEntropy g := by
  rw [← lintegral_liftA (fun z => ENNReal.ofReal (entropyMoment (desc g) z))]
  unfold ReaderBzA.massEnergyEntropy
  refine lintegral_congr_ae ?_
  filter_upwards [lowerA_liftA_ae] with p hp
  show ENNReal.ofReal (g (lowerA (liftA p)).1 (lowerA (liftA p)).2 *
      (1 + ‖p.2‖ ^ 2 + |Real.log (g (lowerA (liftA p)).1 (lowerA (liftA p)).2)|)) = _
  rw [hp]

theorem fed_desc {g : ReaderBzA.E → ReaderBzA.E → ℝ}
    (hm : Measurable (fun p : ReaderBzA.E × ReaderBzA.E => g p.1 p.2))
    (h0 : ∀ x v, 0 ≤ g x v) (hfin : ReaderBzA.massEnergyEntropy g < ⊤) :
    FiniteEntropyDatum (desc g) := by
  refine ⟨ae_of_all _ fun z => h0 _ _, (measurable_desc hm).aestronglyMeasurable, ?_⟩
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_entropyMoment (measurable_desc hm)).aestronglyMeasurable
    (ae_of_all _ fun z => entropyMoment_nonneg (h0 _ _))).1 ?_
  rw [lintegral_moment_desc]
  exact hfin.ne

/-! ### The datum -/

/-- The datum clauses of the frozen theorem for `f0d`. -/
theorem datum_clauses (hD : ReaderBzA.AdmissibleDatum F₀)
    (hR : ∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0) :
    FiniteEntropyDatum (f0d F₀) ∧ BoundedVelocitySupport (f0d F₀) := by
  refine ⟨fed_desc hD.1 hD.2.1 hD.2.2.2, ?_⟩
  obtain ⟨R, hR⟩ := hR
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ae_of_all _ fun z hz => ?_⟩
  exact hR _ _ (lt_of_le_of_lt (le_max_left _ _) hz)

/-- `AdmissibleGlobal.datum`. -/
theorem datum (hD : ReaderBzA.AdmissibleDatum F₀) : FiniteEntropyDatum (f0d F₀) :=
  fed_desc hD.1 hD.2.1 hD.2.2.2

/-! ### The `AdmissibleGlobal` fields -/

theorem measurable_Fd (hAd : ReaderBzA.Admissible F₀ FA) :
    Measurable (fun p : SpaceTimePhase => Fd FA p.1 p.2) :=
  hAd.1.comp (measurable_fst.prodMk (measurable_lowerA.comp measurable_snd))

theorem measurable_Fd_slice (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) :
    Measurable (Fd FA t) :=
  measurable_desc (hAd.1.comp (measurable_const.prodMk measurable_id))

/-- `AdmissibleGlobal.spacetime_measurable`. -/
theorem spacetime_measurable (hAd : ReaderBzA.Admissible F₀ FA) :
    AEStronglyMeasurable (fun p : SpaceTimePhase => Fd FA p.1 p.2)
      (volume.restrict nonnegativeTimes) :=
  (measurable_Fd hAd).aestronglyMeasurable

/-- `AdmissibleGlobal.finite_each_time`. -/
theorem finite_each_time (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ t ∈ Ici (0 : ℝ), FiniteEntropyDatum (Fd FA t) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  obtain ⟨C, hC, hb⟩ := hAd.2.2.2.1.2.2 t
  exact fed_desc (hAd.1.comp (measurable_const.prodMk measurable_id))
    (fun x v => hAd.2.1 t ht' x v) (lt_of_le_of_lt (hb t ⟨ht', le_rfl⟩) hC)

/-- `AdmissibleGlobal.initial`. -/
theorem initial (hAd : ReaderBzA.Admissible F₀ FA) : Fd FA 0 =ᵐ[volume] f0d F₀ :=
  measurePreserving_lowerA.quasiMeasurePreserving.ae_eq_comp hAd.2.2.2.1.2.1

/-- `AdmissibleGlobal.weak_continuity`. -/
theorem weak_continuity (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ ψ : Phase → ℝ, Measurable ψ →
      (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, Fd FA t z * ψ z) (Ici 0) := by
  intro ψ hψ hC
  obtain ⟨C, hC⟩ := hC
  have hcont := hAd.2.2.2.1.1 (fun p => ψ (liftA p)) (hψ.comp measurable_liftA)
    ⟨C, fun p => hC _⟩
  refine hcont.congr fun t _ => ?_
  show ∫ z, Fd FA t z * ψ z = ∫ p, FA t p.1 p.2 * ψ (liftA p) ∂(ReaderBzA.μΩ)
  rw [← integral_liftA (fun z => Fd FA t z * ψ z)]
  refine integral_congr_ae ?_
  filter_upwards [lowerA_liftA_ae] with p hp
  show FA t (lowerA (liftA p)).1 (lowerA (liftA p)).2 * ψ (liftA p) = _
  rw [hp]

/-- `AdmissibleGlobal.uniform_moment`. -/
theorem uniform_moment (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫ z, entropyMoment (Fd FA t) z) ≤ C := by
  intro T _
  obtain ⟨C, hC, hb⟩ := hAd.2.2.2.1.2.2 T
  refine ⟨C.toReal, fun t ht => ?_⟩
  have hm := measurable_entropyMoment (measurable_Fd_slice hAd t)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => entropyMoment_nonneg (hAd.2.1 t ht.1 _ _)) hm.aestronglyMeasurable]
  rw [show (∫⁻ z, ENNReal.ofReal (entropyMoment (Fd FA t) z)) =
      ReaderBzA.massEnergyEntropy (FA t) from lintegral_moment_desc (FA t)]
  exact ENNReal.toReal_mono hC.ne (hb t ht)

end ClosureBz.DBasic

#print axioms ClosureBz.DBasic.Fd_proj
#print axioms ClosureBz.DBasic.f0d_proj
#print axioms ClosureBz.DBasic.datum_clauses
#print axioms ClosureBz.DBasic.datum
#print axioms ClosureBz.DBasic.spacetime_measurable
#print axioms ClosureBz.DBasic.finite_each_time
#print axioms ClosureBz.DBasic.initial
#print axioms ClosureBz.DBasic.weak_continuity
#print axioms ClosureBz.DBasic.uniform_moment
