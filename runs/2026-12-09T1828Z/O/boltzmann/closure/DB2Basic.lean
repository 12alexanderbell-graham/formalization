import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BTest

/-! W21a `DB2Basic` (run 2026-12-09T1828Z, wave 6): reader B2 ⇒ frozen′, the basic fields.
From a reader-B2 datum `F₀` and solution `FB`, the descended frozen objects
`Fd FB = fun t z => FB t (repX z.1, z.2)` and `f0d F₀ = fun z => F₀ (repX z.1, z.2)` satisfy:
the datum clauses (`FiniteEntropyDatum f0d ∧ BoundedVelocitySupport f0d`), and the
`AdmissibleGlobal` fields `datum`, `spacetime_measurable`, `finite_each_time`, `initial`,
`weak_continuity`, `uniform_moment`, each stated verbatim. -/

noncomputable section

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.DB2Basic

open ClosureBz.Torus

/-- The descended frozen evolution; unfolds to the brief's lambda by `rfl`. -/
abbrev Fd (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)

/-- The descended frozen datum; unfolds to the brief's lambda by `rfl`. -/
abbrev f0d (F₀ : ReaderBzB2.Ph → ℝ) : Density :=
  fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)

example (FB : ℝ → ReaderBzB2.Ph → ℝ) :
    Fd FB = fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2) := rfl
example (F₀ : ReaderBzB2.Ph → ℝ) :
    f0d F₀ = fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2) := rfl

/-! ### General transport lemmas for `g ↦ fun z => g (repX z.1, z.2)` -/

/-- The descended density of `g`. -/
abbrev desc (g : ReaderBzB2.Ph → ℝ) : Density := fun z => g (ClosureBz.Torus.repX z.1, z.2)

/-- Periodicity: the descended density at a lifted point. -/
theorem desc_liftP {g : ReaderBzB2.Ph → ℝ} (hg : ReaderBzB2.PerX (fun x => fun v => g (x, v)))
    (p : ReaderBzB2.Ph) : desc g (liftP p) = g p := by
  have hp : ∀ (_ : ℝ) (x : ReaderBzC.Xs) (v : ReaderBzC.Vel) (i : Fin 3),
      g (x + (Pi.single i 1 : ReaderBzC.Xs), v) = g (x, v) :=
    fun _ x v i => congrFun (hg x i) v
  exact ClosureBz.Test.periodic_repX
    (φ := fun (_ : ℝ) (x : ReaderBzC.Xs) (v : ReaderBzC.Vel) => g (x, v)) hp 0 p.1 p.2

theorem measurable_desc {g : ReaderBzB2.Ph → ℝ} (hm : Measurable g) : Measurable (desc g) :=
  hm.comp measurable_lowerP

theorem measurable_entropyMoment {f : Density} (hf : Measurable f) :
    Measurable (entropyMoment f) := by
  unfold entropyMoment
  exact hf.mul ((measurable_const.add (measurable_snd.norm.pow_const 2)).add
    (Real.measurable_log.comp hf).abs)

theorem entropyMoment_nonneg {f : Density} {z : Phase} (hz : 0 ≤ f z) :
    0 ≤ entropyMoment f z := by
  unfold entropyMoment
  positivity

theorem lintegral_moment_desc {g : ReaderBzB2.Ph → ℝ}
    (hg : ReaderBzB2.PerX (fun x => fun v => g (x, v))) :
    ∫⁻ z, ENNReal.ofReal (entropyMoment (desc g) z) =
      ∫⁻ p, ENNReal.ofReal (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|)) ∂(ReaderBzB2.Ωμ) := by
  rw [← lintegral_liftP (fun z => ENNReal.ofReal (entropyMoment (desc g) z))]
  refine lintegral_congr fun p => ?_
  show ENNReal.ofReal (desc g (liftP p) * (1 + ‖p.2‖ ^ 2 + |Real.log (desc g (liftP p))|)) = _
  rw [desc_liftP hg]

theorem fed_desc {g : ReaderBzB2.Ph → ℝ} (hm : Measurable g) (h0 : ∀ p, 0 ≤ g p)
    (hg : ReaderBzB2.PerX (fun x => fun v => g (x, v)))
    (hfin : ∫⁻ p, ENNReal.ofReal (g p * (1 + ‖p.2‖ ^ 2 + |Real.log (g p)|)) ∂(ReaderBzB2.Ωμ) < ⊤) :
    FiniteEntropyDatum (desc g) := by
  refine ⟨ae_of_all _ fun z => h0 _, (measurable_desc hm).aestronglyMeasurable, ?_⟩
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_entropyMoment (measurable_desc hm)).aestronglyMeasurable
    (ae_of_all _ fun z => entropyMoment_nonneg (h0 _))).1 ?_
  rw [lintegral_moment_desc hg]
  exact hfin.ne

variable {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}

/-! ### Periodicity: the descended objects at lifted points -/

theorem Fd_liftP (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Fd FB t (liftP p) = FB t p :=
  desc_liftP (hAd.2.2.1 t ht) p

theorem f0d_liftP (hD : ReaderBzB2.DatumOK F₀) (p : ReaderBzB2.Ph) :
    f0d F₀ (liftP p) = F₀ p :=
  desc_liftP hD.2.2.1 p

/-! ### The datum -/

/-- `AdmissibleGlobal.datum`. -/
theorem datum (hD : ReaderBzB2.DatumOK F₀) : FiniteEntropyDatum (f0d F₀) :=
  fed_desc hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.2

/-- The datum clauses of the frozen theorem for `f0d`. -/
theorem datum_clauses (hD : ReaderBzB2.DatumOK F₀) :
    FiniteEntropyDatum (f0d F₀) ∧ BoundedVelocitySupport (f0d F₀) := by
  refine ⟨datum hD, ?_⟩
  obtain ⟨R, hR⟩ := hD.2.2.2.1
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ae_of_all _ fun z hz => ?_⟩
  exact hR _ _ (lt_of_le_of_lt (le_max_left _ _) hz)

/-! ### The `AdmissibleGlobal` fields -/

theorem measurable_Fd (hAd : ReaderBzB2.Admissible F₀ FB) :
    Measurable (fun p : SpaceTimePhase => Fd FB p.1 p.2) :=
  hAd.1.comp (measurable_fst.prodMk (measurable_lowerP.comp measurable_snd))

theorem measurable_slice (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) :
    Measurable (FB t) :=
  hAd.1.comp (measurable_const.prodMk measurable_id)

theorem measurable_Fd_slice (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) :
    Measurable (Fd FB t) :=
  measurable_desc (measurable_slice hAd t)

/-- `AdmissibleGlobal.spacetime_measurable`. -/
theorem spacetime_measurable (hAd : ReaderBzB2.Admissible F₀ FB) :
    AEStronglyMeasurable (fun p : SpaceTimePhase => Fd FB p.1 p.2)
      (volume.restrict nonnegativeTimes) :=
  (measurable_Fd hAd).aestronglyMeasurable

/-- `AdmissibleGlobal.finite_each_time`. -/
theorem finite_each_time (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ t ∈ Ici (0 : ℝ), FiniteEntropyDatum (Fd FB t) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  obtain ⟨C, hb⟩ := hAd.2.2.2.2.2.2.1 t ht'
  exact fed_desc (measurable_slice hAd t) (hAd.2.1 t ht') (hAd.2.2.1 t ht')
    (lt_of_le_of_lt (hb t ⟨ht', le_rfl⟩) ENNReal.coe_lt_top)

/-- `AdmissibleGlobal.initial`. -/
theorem initial (hAd : ReaderBzB2.Admissible F₀ FB) : Fd FB 0 =ᵐ[volume] f0d F₀ :=
  measurePreserving_lowerP.quasiMeasurePreserving.ae_eq_comp hAd.2.2.2.2.1

/-- `AdmissibleGlobal.weak_continuity`. -/
theorem weak_continuity (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ ψ : Phase → ℝ, Measurable ψ →
      (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, Fd FB t z * ψ z) (Ici 0) := by
  intro ψ hψ hC
  obtain ⟨C, hC⟩ := hC
  have hcont := hAd.2.2.2.2.2.1 (fun p => ψ (liftP p)) (hψ.comp measurable_liftP)
    ⟨C, fun p => hC _⟩
  refine hcont.congr fun t ht => ?_
  show ∫ z, Fd FB t z * ψ z = ∫ p, FB t p * ψ (liftP p) ∂(ReaderBzB2.Ωμ)
  rw [← integral_liftP (fun z => Fd FB t z * ψ z)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show Fd FB t (liftP p) * ψ (liftP p) = _
  rw [Fd_liftP hAd ht]

/-- `AdmissibleGlobal.uniform_moment`. -/
theorem uniform_moment (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫ z, entropyMoment (Fd FB t) z) ≤ C := by
  intro T hT
  obtain ⟨C, hb⟩ := hAd.2.2.2.2.2.2.1 T hT
  refine ⟨(C : ℝ), fun t ht => ?_⟩
  have hm := measurable_entropyMoment (measurable_Fd_slice hAd t)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => entropyMoment_nonneg (hAd.2.1 t ht.1 _)) hm.aestronglyMeasurable]
  rw [show (∫⁻ z, ENNReal.ofReal (entropyMoment (Fd FB t) z)) =
      ∫⁻ p, ENNReal.ofReal (FB t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB t p)|)) ∂(ReaderBzB2.Ωμ)
      from lintegral_moment_desc (hAd.2.2.1 t ht.1)]
  have := ENNReal.toReal_mono ENNReal.coe_ne_top (hb t ht)
  simpa using this

end ClosureBz.DB2Basic

#print axioms ClosureBz.DB2Basic.desc_liftP
#print axioms ClosureBz.DB2Basic.Fd_liftP
#print axioms ClosureBz.DB2Basic.f0d_liftP
#print axioms ClosureBz.DB2Basic.datum_clauses
#print axioms ClosureBz.DB2Basic.datum
#print axioms ClosureBz.DB2Basic.spacetime_measurable
#print axioms ClosureBz.DB2Basic.finite_each_time
#print axioms ClosureBz.DB2Basic.initial
#print axioms ClosureBz.DB2Basic.weak_continuity
#print axioms ClosureBz.DB2Basic.uniform_moment
