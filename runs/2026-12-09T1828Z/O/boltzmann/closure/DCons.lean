import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BPieces
import Closure.ATorus
import Closure.ARenorm
import Closure.AClauseIII
import Closure.AClauseA

/-!
# W13b `DCons` (run 2026-12-09T1828Z, wave 4): reader A ⇒ frozen′, conservation clauses

From reader A's admissible solution `FA` with datum `F₀`, the descended frozen objects
`Fd t z = FA t (torusRepresentative z.1) z.2` and `f0d z = F₀ (torusRepresentative z.1) z.2`
satisfy the frozen `AdmissibleGlobal` fields `momentum_conservation`, `energy_inequality`,
`entropy_inequality`; distinctness at some `t ≥ 0` and strong `L¹` continuity descend too.
-/

noncomputable section

namespace ClosureBz.DCons

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness ClosureBz.ATorus
open scoped ENNReal

/-! ## The descended objects -/

/-- The descended evolution; `rfl`-equal to the brief's lambda. -/
abbrev Fd (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2

/-- The second descended evolution (same construction, for `GA`). -/
abbrev Gd (GA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => GA t (torusRepresentative z.1) z.2

/-- The descended datum; `rfl`-equal to the brief's lambda. -/
abbrev f0d (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) : Density :=
  fun (z : Phase) => F₀ (torusRepresentative z.1) z.2

example (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) :
    Fd FA = fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2 := rfl
example (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) :
    f0d F₀ = fun (z : Phase) => F₀ (torusRepresentative z.1) z.2 := rfl

variable {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA GA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}

/-! ## Periodicity and lifting -/

theorem Fd_proj (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t)
    (x v : ReaderBzA.E) : Fd FA t (torusProjection x, v) = FA t x v :=
  ARenorm.periodic_rep (hAd.2.2.1 t ht v) x

theorem f0d_proj (hD : ReaderBzA.AdmissibleDatum F₀) (x v : ReaderBzA.E) :
    f0d F₀ (torusProjection x, v) = F₀ x v :=
  ARenorm.periodic_rep (hD.2.2.1 v) x

theorem lift_Fd (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) :
    (fun x v => Fd FA t (torusProjection x, v)) = FA t := by
  funext x v
  exact Fd_proj hAd ht x v

theorem lift_f0d (hD : ReaderBzA.AdmissibleDatum F₀) :
    (fun x v => f0d F₀ (torusProjection x, v)) = F₀ := by
  funext x v
  exact f0d_proj hD x v

/-- Without periodicity: the lift of the descended slice agrees with the slice a.e. on `μΩ`. -/
theorem lift_ae (H : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) (t : ℝ) :
    (fun p : ReaderBzA.E × ReaderBzA.E => Fd H t (liftA p)) =ᵐ[ReaderBzA.μΩ]
      fun p => H t p.1 p.2 := by
  filter_upwards [lowerA_liftA_ae] with p hp
  show H t (lowerA (liftA p)).1 (lowerA (liftA p)).2 = H t p.1 p.2
  rw [hp]

theorem measurable_Fd (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) : Measurable (Fd FA t) :=
  hAd.1.comp (measurable_const.prodMk ((measurable_reprA.comp measurable_fst).prodMk
    measurable_snd))

theorem measurable_f0d (hD : ReaderBzA.AdmissibleDatum F₀) : Measurable (f0d F₀) :=
  hD.1.comp measurable_lowerA

theorem Fd_nonneg (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    0 ≤ Fd FA t z :=
  hAd.2.1 t ht _ _

/-! ## Momentum -/

theorem momentum_conservation (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ t ∈ Ici (0 : ℝ), momentum (Fd FA t) = momentum (f0d F₀) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hmom := (hAd.2.2.2.2.2.2.1 t ht').2
  have e1 : momentum (Fd FA t) =
      ∫ p : ReaderBzA.E × ReaderBzA.E, FA t p.1 p.2 • p.2 ∂(ReaderBzA.μΩ) := by
    rw [momentum, ← integral_liftA (fun z : Phase => Fd FA t z • z.2)]
    refine integral_congr_ae ?_
    filter_upwards [lift_ae FA t] with p hp
    show Fd FA t (liftA p) • p.2 = _
    rw [hp]
  have e2 : momentum (f0d F₀) =
      ∫ p : ReaderBzA.E × ReaderBzA.E, F₀ p.1 p.2 • p.2 ∂(ReaderBzA.μΩ) := by
    rw [momentum, ← integral_liftA (fun z : Phase => f0d F₀ z • z.2)]
    refine integral_congr_ae ?_
    filter_upwards [lowerA_liftA_ae] with p hp
    show F₀ (lowerA (liftA p)).1 (lowerA (liftA p)).2 • p.2 = _
    rw [hp]
  rw [e1, e2]
  exact hmom

/-! ## Energy -/

theorem energy_eq_toReal {g : Density} (hg : ∀ z, 0 ≤ g z) (hm : Measurable g) :
    energy g = (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * g z)).toReal := by
  unfold energy
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => mul_nonneg (by positivity) (hg z))
    (((measurable_snd.norm.pow_const 2).mul hm).aestronglyMeasurable)

theorem energy_inequality (hD : ReaderBzA.AdmissibleDatum F₀)
    (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ t ∈ Ici (0 : ℝ), energy (Fd FA t) ≤ energy (f0d F₀) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hen := hAd.2.2.2.2.2.2.2.1 t ht'
  have e1 : (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * Fd FA t z)) =
      ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal (‖p.2‖ ^ 2 * FA t p.1 p.2)
        ∂(ReaderBzA.μΩ) := by
    rw [← lintegral_liftA (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2 * Fd FA t z))]
    refine lintegral_congr fun p => ?_
    show ENNReal.ofReal (‖p.2‖ ^ 2 * Fd FA t (torusProjection p.1, p.2)) = _
    rw [Fd_proj hAd ht' p.1 p.2]
  have e2 : (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f0d F₀ z)) =
      ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p.1 p.2)
        ∂(ReaderBzA.μΩ) := by
    rw [← lintegral_liftA (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2 * f0d F₀ z))]
    refine lintegral_congr fun p => ?_
    show ENNReal.ofReal (‖p.2‖ ^ 2 * f0d F₀ (torusProjection p.1, p.2)) = _
    rw [f0d_proj hD p.1 p.2]
  have hfin : (∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p.1 p.2)
      ∂(ReaderBzA.μΩ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hD.2.2.2.ne ?_
    unfold ReaderBzA.massEnergyEntropy
    refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
    have h0 := hD.2.1 p.1 p.2
    have h1 : 0 ≤ F₀ p.1 p.2 * (1 + |Real.log (F₀ p.1 p.2)|) := by positivity
    nlinarith
  rw [energy_eq_toReal (Fd_nonneg hAd ht') (measurable_Fd hAd t),
    energy_eq_toReal (fun z => hD.2.1 _ _) (measurable_f0d hD), e1, e2]
  exact ENNReal.toReal_mono hfin hen

/-! ## Entropy -/

theorem datum_f0d (hD : ReaderBzA.AdmissibleDatum F₀) : FiniteEntropyDatum (f0d F₀) := by
  have hm := measurable_f0d hD
  have h0 : ∀ z, 0 ≤ f0d F₀ z := fun z => hD.2.1 _ _
  refine ⟨ae_of_all _ h0, hm.aestronglyMeasurable, ?_⟩
  have hmm : Measurable (entropyMoment (f0d F₀)) := by
    unfold entropyMoment
    exact hm.mul ((measurable_const.add (measurable_snd.norm.pow_const 2)).add
      (Real.measurable_log.comp hm).abs)
  have hnn : ∀ z, 0 ≤ entropyMoment (f0d F₀) z := fun z => by
    unfold entropyMoment
    have := h0 z
    positivity
  refine ⟨hmm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2 ?_⟩
  have e : (∫⁻ z, ENNReal.ofReal (entropyMoment (f0d F₀) z)) =
      ReaderBzA.massEnergyEntropy F₀ := by
    unfold ReaderBzA.massEnergyEntropy
    rw [← lintegral_liftA (fun z : Phase => ENNReal.ofReal (entropyMoment (f0d F₀) z))]
    refine lintegral_congr fun p => ?_
    show ENNReal.ofReal (f0d F₀ (torusProjection p.1, p.2) *
      (1 + ‖p.2‖ ^ 2 + |Real.log (f0d F₀ (torusProjection p.1, p.2))|)) = _
    rw [f0d_proj hD p.1 p.2]
  rw [e]
  exact hD.2.2.2

theorem ofReal_relEnt_le {g : Density} (hg : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (relativeEntropy g) ≤
      ∫⁻ z, ENNReal.ofReal (g z * Real.log (g z / maxwellian z.2) - g z + maxwellian z.2) := by
  unfold relativeEntropy
  by_cases hi : Integrable
      (fun z : Phase => g z * Real.log (g z / maxwellian z.2) - g z + maxwellian z.2)
  · rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => ClosureBz.Pieces.relEnt_integrand_nonneg (hg z) z.2)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

theorem entropy_inequality (hD : ReaderBzA.AdmissibleDatum F₀)
    (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ t ∈ Ici (0 : ℝ),
      ENNReal.ofReal (relativeEntropy (Fd FA t)) +
        (∫⁻ s in Icc (0 : ℝ) t, entropyDissipation (Fd FA s)) ≤
          ENNReal.ofReal (relativeEntropy (f0d F₀)) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hent := hAd.2.2.2.2.2.2.2.2 t ht'
  have e1 : ReaderBzA.HM (FA t) = ∫⁻ z, ENNReal.ofReal (Fd FA t z *
      Real.log (Fd FA t z / maxwellian z.2) - Fd FA t z + maxwellian z.2) := by
    rw [← AClauseIII.HM_lift (Fd FA t), lift_Fd hAd ht']
  have e2 : ReaderBzA.HM F₀ = ENNReal.ofReal (relativeEntropy (f0d F₀)) := by
    rw [← AClauseIII.ofReal_relEnt (datum_f0d hD) (EventuallyEq.refl _ _),
      ← AClauseIII.HM_lift (f0d F₀), lift_f0d hD]
  have e3 : (∫⁻ s in Icc (0 : ℝ) t, ReaderBzA.D (FA s)) =
      ∫⁻ s in Icc (0 : ℝ) t, entropyDissipation (Fd FA s) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [← AClauseIII.D_lift (Fd FA s), lift_Fd hAd hs.1]
  rw [e1, e2, e3] at hent
  refine le_trans ?_ hent
  gcongr
  exact ofReal_relEnt_le (Fd_nonneg hAd ht')

/-! ## Distinctness -/

theorem distinct' (h : ∃ t : ℝ, 0 ≤ t ∧
      ¬ ((fun p : ReaderBzA.E × ReaderBzA.E => FA t p.1 p.2) =ᵐ[ReaderBzA.μΩ]
        fun p => GA t p.1 p.2)) :
    ∃ t : ℝ, 0 ≤ t ∧ ¬ (Fd FA t =ᵐ[volume] Gd GA t) := by
  obtain ⟨t, ht, hne⟩ := h
  refine ⟨t, ht, fun he => hne ?_⟩
  have h1 := (ae_eq_liftA_iff (Fd FA t) (Gd GA t)).2 he
  exact (lift_ae FA t).symm.trans (h1.trans (lift_ae GA t))

/-! ## Strong `L¹` continuity -/

theorem eLpNorm_Fd (hAd : ReaderBzA.Admissible F₀ FA) (s t : ℝ) :
    eLpNorm (fun z => Fd FA s z - Fd FA t z) 1 volume =
      ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal |FA s p.1 p.2 - FA t p.1 p.2|
        ∂(ReaderBzA.μΩ) := by
  rw [ClosureBz.Pieces.eLpNorm_one_eq_of_aesm (fun z => Fd FA s z - Fd FA t z)
    ((measurable_Fd hAd s).sub (measurable_Fd hAd t)).aestronglyMeasurable,
    ← lintegral_liftA (fun z : Phase => ENNReal.ofReal |Fd FA s z - Fd FA t z|)]
  refine lintegral_congr_ae ?_
  filter_upwards [lift_ae FA s, lift_ae FA t] with p h1 h2
  show ENNReal.ofReal |Fd FA s (liftA p) - Fd FA t (liftA p)| = _
  rw [h1, h2]

theorem strong_cont (hAd : ReaderBzA.Admissible F₀ FA) (T : ℝ) (hT : 0 < T)
    (hS : ReaderBzA.StronglyContL1On FA T) : ∀ t ∈ Icc 0 T,
    Tendsto (fun s => eLpNorm (fun z => Fd FA s z - Fd FA t z) 1 volume)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  intro t ht
  exact (hS t ht).congr fun s => (eLpNorm_Fd hAd s t).symm

end ClosureBz.DCons

#print axioms ClosureBz.DCons.momentum_conservation
#print axioms ClosureBz.DCons.energy_inequality
#print axioms ClosureBz.DCons.entropy_inequality
#print axioms ClosureBz.DCons.distinct'
#print axioms ClosureBz.DCons.strong_cont
