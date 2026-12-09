import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.AClauseIII
import Closure.B2III

/-!
# W21b `DB2Cons` (run 2026-12-09T1828Z, wave 6): reader B2 ⇒ frozen′, conservation clauses

From reader B2's admissible solution `FB` with datum `F₀`, the descended frozen objects
`Fd t z = FB t (repX z.1, z.2)` and `f0d z = F₀ (repX z.1, z.2)` satisfy the frozen
`AdmissibleGlobal` fields `momentum_conservation`, `energy_inequality`, `entropy_inequality`;
distinctness at some `t ≥ 0` and strong `L¹` continuity descend too.

The dissipation term: `Dint FB t` is a joint `∫⁻` over `Ioc 0 t`; Tonelli (`lintegral_prod`, using
the joint measurability of `FB` and of B2's `Φ`) splits it into `∫⁻ s in Ioc 0 t`, whose inner
integral is `entropyDissipation (Fd s)` (`B2III.dInt_lift` and periodicity), and `Ioc 0 t`,
`Icc 0 t` differ by a null set.
-/

noncomputable section

namespace ClosureBz.DB2Cons

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal

/-! ## The descended objects -/

/-- The descended evolution; `rfl`-equal to the brief's lambda. -/
abbrev Fd (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)

/-- The second descended evolution (same construction, for `GB`). -/
abbrev Gd (GB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => GB t (ClosureBz.Torus.repX z.1, z.2)

/-- The descended datum; `rfl`-equal to the brief's lambda. -/
abbrev f0d (F₀ : ReaderBzB2.Ph → ℝ) : Density :=
  fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)

example (FB : ℝ → ReaderBzB2.Ph → ℝ) :
    Fd FB = fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2) := rfl
example (F₀ : ReaderBzB2.Ph → ℝ) :
    f0d F₀ = fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2) := rfl

variable {F₀ : ReaderBzB2.Ph → ℝ} {FB GB : ℝ → ReaderBzB2.Ph → ℝ}

/-! ## Periodicity and lifting -/

/-- A `PerX` function is invariant under `repX ∘ piX` (integer shifts of both signs). -/
theorem per_rep {g : ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ} (hg : ReaderBzB2.PerX g)
    (y : ReaderBzB2.Sp) (v : ReaderBzB2.Vel) : g (repX (piX y)) v = g y v :=
  ClosureBz.Test.periodic_repX (φ := fun _ x v => g x v) (fun _ x v i => congrFun (hg x i) v)
    0 y v

theorem Fd_lift (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Fd FB t (liftP p) = FB t p :=
  per_rep (g := fun x v => FB t (x, v)) (hAd.2.2.1 t ht) p.1 p.2

theorem f0d_lift (hD : ReaderBzB2.DatumOK F₀) (p : ReaderBzB2.Ph) :
    f0d F₀ (liftP p) = F₀ p :=
  per_rep (g := fun x v => F₀ (x, v)) hD.2.2.1 p.1 p.2

theorem lift_Fd (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) :
    (fun p => Fd FB t (liftP p)) = FB t :=
  funext fun p => Fd_lift hAd ht p

theorem lift_f0d (hD : ReaderBzB2.DatumOK F₀) :
    (fun p => f0d F₀ (liftP p)) = F₀ :=
  funext fun p => f0d_lift hD p

/-- Without periodicity: the lift of the descended slice agrees with the slice a.e. on `Ωμ`. -/
theorem lift_ae (H : ℝ → ReaderBzB2.Ph → ℝ) (t : ℝ) :
    (fun p : ReaderBzB2.Ph => Fd H t (liftP p)) =ᵐ[ReaderBzB2.Ωμ] H t := by
  filter_upwards [lowerP_liftP_ae] with p hp
  show H t (lowerP (liftP p)) = H t p
  rw [hp]

theorem measurable_Fd (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) : Measurable (Fd FB t) :=
  hAd.1.comp (measurable_const.prodMk measurable_lowerP)

theorem measurable_f0d (hD : ReaderBzB2.DatumOK F₀) : Measurable (f0d F₀) :=
  hD.1.comp measurable_lowerP

theorem Fd_nonneg (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (z : Phase) :
    0 ≤ Fd FB t z :=
  hAd.2.1 t ht _

/-! ## Momentum -/

theorem momentum_conservation (hD : ReaderBzB2.DatumOK F₀)
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ t ∈ Ici (0 : ℝ), momentum (Fd FB t) = momentum (f0d F₀) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hmom := hAd.2.2.2.2.2.2.2.2.2.2.1 t ht'
  calc momentum (Fd FB t)
      = ∫ p, Fd FB t (liftP p) • (liftP p).2 ∂(ReaderBzC.μΩ) :=
        (integral_liftP (fun z : Phase => Fd FB t z • z.2)).symm
    _ = ∫ p, FB t p • p.2 ∂(ReaderBzB2.Ωμ) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        show Fd FB t (liftP p) • p.2 = _
        rw [Fd_lift hAd ht' p]
    _ = ∫ p, F₀ p • p.2 ∂(ReaderBzB2.Ωμ) := hmom
    _ = ∫ p, f0d F₀ (liftP p) • (liftP p).2 ∂(ReaderBzC.μΩ) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        show _ = f0d F₀ (liftP p) • p.2
        rw [f0d_lift hD p]
    _ = momentum (f0d F₀) := integral_liftP (fun z : Phase => f0d F₀ z • z.2)

/-! ## Energy -/

theorem energy_eq_toReal {g : Density} (hg : ∀ z, 0 ≤ g z) (hm : Measurable g) :
    energy g = (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * g z)).toReal := by
  unfold energy
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => mul_nonneg (by positivity) (hg z))
    (((measurable_snd.norm.pow_const 2).mul hm).aestronglyMeasurable)

theorem energy_inequality (hD : ReaderBzB2.DatumOK F₀)
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ t ∈ Ici (0 : ℝ), energy (Fd FB t) ≤ energy (f0d F₀) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hen := hAd.2.2.2.2.2.2.2.2.2.2.2.1 t ht'
  have e1 : (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * Fd FB t z)) =
      ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * FB t p) ∂(ReaderBzB2.Ωμ) := by
    rw [← ClosureBz.B2III.energy_lift (Fd FB t)]
    refine lintegral_congr fun p => ?_
    rw [Fd_lift hAd ht' p]
  have e2 : (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * f0d F₀ z)) =
      ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p) ∂(ReaderBzB2.Ωμ) := by
    rw [← ClosureBz.B2III.energy_lift (f0d F₀)]
    refine lintegral_congr fun p => ?_
    rw [f0d_lift hD p]
  have hfin : (∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2 * F₀ p) ∂(ReaderBzB2.Ωμ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hD.2.2.2.2.ne ?_
    refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
    have h0 := hD.2.1 p
    have h1 : 0 ≤ F₀ p * (1 + |Real.log (F₀ p)|) := by positivity
    nlinarith
  rw [energy_eq_toReal (Fd_nonneg hAd ht') (measurable_Fd hAd t),
    energy_eq_toReal (fun z => hD.2.1 _) (measurable_f0d hD), e1, e2]
  exact ENNReal.toReal_mono hfin hen

/-! ## Entropy -/

theorem datum_f0d (hD : ReaderBzB2.DatumOK F₀) : FiniteEntropyDatum (f0d F₀) := by
  have hm := measurable_f0d hD
  have h0 : ∀ z, 0 ≤ f0d F₀ z := fun z => hD.2.1 _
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
      ∫⁻ p, ENNReal.ofReal (F₀ p * (1 + ‖p.2‖ ^ 2 + |Real.log (F₀ p)|)) ∂(ReaderBzB2.Ωμ) := by
    rw [← lintegral_liftP (fun z : Phase => ENNReal.ofReal (entropyMoment (f0d F₀) z))]
    refine lintegral_congr fun p => ?_
    show ENNReal.ofReal (f0d F₀ (liftP p) *
      (1 + ‖p.2‖ ^ 2 + |Real.log (f0d F₀ (liftP p))|)) = _
    rw [f0d_lift hD p]
  rw [e]
  exact hD.2.2.2.2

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

/-- B2's `Φ` is jointly measurable. -/
theorem measurable_Φ : Measurable (fun p : ℝ × ℝ => ReaderBzB2.Φ p.1 p.2) := by
  unfold ReaderBzB2.Φ
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)
  refine Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const ?_)
  exact ((measurable_fst.sub measurable_snd).mul ((Real.measurable_log.comp measurable_fst).sub
    (Real.measurable_log.comp measurable_snd))).ennreal_ofReal

theorem continuous_aC : Continuous (fun q : ReaderBzB2.Vel × (ReaderBzB2.Vel × ReaderBzB2.Sph) =>
    ReaderBzB2.aC q.1 q.2.1 q.2.2) := by
  unfold ReaderBzB2.aC
  fun_prop

theorem continuous_vP : Continuous (fun q : ReaderBzB2.Vel × (ReaderBzB2.Vel × ReaderBzB2.Sph) =>
    ReaderBzB2.vP q.1 q.2.1 q.2.2) := by
  unfold ReaderBzB2.vP
  exact continuous_fst.sub (continuous_aC.smul (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)))

theorem continuous_vsP : Continuous (fun q : ReaderBzB2.Vel × (ReaderBzB2.Vel × ReaderBzB2.Sph) =>
    ReaderBzB2.vsP q.1 q.2.1 q.2.2) := by
  unfold ReaderBzB2.vsP
  exact (continuous_fst.comp continuous_snd).add (continuous_aC.smul (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)))

/-- The integrand of `Dint` is jointly measurable in `(s, x, v, v_*, ω)`. -/
theorem measurable_dInt (hAd : ReaderBzB2.Admissible F₀ FB) :
    Measurable (fun r : ℝ × (ReaderBzB2.Ph × (ReaderBzB2.Vel × ReaderBzB2.Sph)) =>
      ReaderBzB2.dInt (fun x v => FB r.1 (x, v)) r.2) := by
  have hm : Measurable (fun p : ℝ × ReaderBzB2.Ph => FB p.1 p.2) := hAd.1
  have hq : Measurable (fun r : ℝ × (ReaderBzB2.Ph × (ReaderBzB2.Vel × ReaderBzB2.Sph)) =>
      ((r.2.1.2, r.2.2) : ReaderBzB2.Vel × (ReaderBzB2.Vel × ReaderBzB2.Sph))) := by
    fun_prop
  have hx : Measurable (fun r : ℝ × (ReaderBzB2.Ph × (ReaderBzB2.Vel × ReaderBzB2.Sph)) =>
      r.2.1.1) := by fun_prop
  have ht : Measurable (fun r : ℝ × (ReaderBzB2.Ph × (ReaderBzB2.Vel × ReaderBzB2.Sph)) =>
      r.1) := measurable_fst
  have hA1 := hm.comp (ht.prodMk (hx.prodMk (continuous_vP.measurable.comp hq)))
  have hA2 := hm.comp (ht.prodMk (hx.prodMk (continuous_vsP.measurable.comp hq)))
  have hB1 := hm.comp (ht.prodMk (hx.prodMk
    (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hB2 := hm.comp (ht.prodMk (hx.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hΦ := measurable_Φ.comp ((hA1.mul hA2).prodMk (hB1.mul hB2))
  have hK := (continuous_aC.measurable.comp hq).abs.ennreal_ofReal
  unfold ReaderBzB2.dInt
  exact hK.mul hΦ

/-- Tonelli: the frozen time integral of the dissipation is at most B2's `Dint`. -/
theorem dissip_le_Dint (hAd : ReaderBzB2.Admissible F₀ FB) (t : ℝ) :
    (∫⁻ s in Icc (0 : ℝ) t, entropyDissipation (Fd FB s)) ≤ ReaderBzB2.Dint FB t := by
  have e : ∀ s ∈ Ioc (0 : ℝ) t, entropyDissipation (Fd FB s) =
      (1 / 4 : ℝ≥0∞) * ∫⁻ q, ReaderBzB2.dInt (fun x v => FB s (x, v)) q
        ∂(ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ)) := by
    intro s hs
    have hl : (fun x v => Fd FB s (liftP (x, v))) = fun x v => FB s (x, v) := by
      funext x v
      exact Fd_lift hAd hs.1.le (x, v)
    rw [← ClosureBz.B2III.dInt_lift (Fd FB s) (Fd_nonneg hAd hs.1.le), hl]
  have hprod := lintegral_prod
    (μ := (volume : Measure ℝ).restrict (Ioc 0 t))
    (ν := ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ))
    _ (measurable_dInt hAd).aemeasurable
  calc (∫⁻ s in Icc (0 : ℝ) t, entropyDissipation (Fd FB s))
      = ∫⁻ s in Ioc (0 : ℝ) t, entropyDissipation (Fd FB s) := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    _ = ∫⁻ s in Ioc (0 : ℝ) t, (1 / 4 : ℝ≥0∞) *
          ∫⁻ q, ReaderBzB2.dInt (fun x v => FB s (x, v)) q
            ∂(ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ)) :=
        setLIntegral_congr_fun measurableSet_Ioc e
    _ = (1 / 4 : ℝ≥0∞) * ∫⁻ s in Ioc (0 : ℝ) t,
          ∫⁻ q, ReaderBzB2.dInt (fun x v => FB s (x, v)) q
            ∂(ReaderBzB2.Ωμ.prod ((volume : Measure ReaderBzB2.Vel).prod ReaderBzB2.σ)) :=
        lintegral_const_mul' _ _ (by simp)
    _ = ReaderBzB2.Dint FB t := by
        unfold ReaderBzB2.Dint
        rw [hprod]
    _ ≤ ReaderBzB2.Dint FB t := le_rfl

theorem entropy_inequality (hD : ReaderBzB2.DatumOK F₀)
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ t ∈ Ici (0 : ℝ),
      ENNReal.ofReal (relativeEntropy (Fd FB t)) +
        (∫⁻ s in Icc (0 : ℝ) t, entropyDissipation (Fd FB s)) ≤
          ENNReal.ofReal (relativeEntropy (f0d F₀)) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hent := hAd.2.2.2.2.2.2.2.2.2.2.2.2 t ht'
  have e1 : ReaderBzB2.HM (FB t) = ∫⁻ z, ENNReal.ofReal (Fd FB t z *
      Real.log (Fd FB t z / maxwellian z.2) - Fd FB t z + maxwellian z.2) := by
    rw [← ClosureBz.B2III.HM_lift (Fd FB t), lift_Fd hAd ht']
  have e2 : ReaderBzB2.HM F₀ = ENNReal.ofReal (relativeEntropy (f0d F₀)) := by
    rw [← ClosureBz.AClauseIII.ofReal_relEnt (datum_f0d hD) (EventuallyEq.refl _ _),
      ← ClosureBz.B2III.HM_lift (f0d F₀), lift_f0d hD]
  rw [e1, e2] at hent
  refine le_trans ?_ hent
  gcongr
  · exact ofReal_relEnt_le (Fd_nonneg hAd ht')
  · exact dissip_le_Dint hAd t

/-! ## Distinctness -/

theorem distinct' (h : ∃ t : ℝ, 0 ≤ t ∧ ¬ (FB t =ᵐ[ReaderBzB2.Ωμ] GB t)) :
    ∃ t : ℝ, 0 ≤ t ∧ ¬ (Fd FB t =ᵐ[volume] Gd GB t) := by
  obtain ⟨t, ht, hne⟩ := h
  refine ⟨t, ht, fun he => hne ?_⟩
  have h1 := (ae_eq_liftP_iff (Fd FB t) (Gd GB t)).2 he
  exact (lift_ae FB t).symm.trans (h1.trans (lift_ae GB t))

/-! ## Strong `L¹` continuity -/

theorem eLpNorm_Fd (hAd : ReaderBzB2.Admissible F₀ FB) (s t : ℝ) :
    eLpNorm (fun z => Fd FB s z - Fd FB t z) 1 volume =
      ∫⁻ p, ENNReal.ofReal |FB s p - FB t p| ∂(ReaderBzB2.Ωμ) := by
  rw [ClosureBz.Pieces.eLpNorm_one_eq_of_aesm (fun z => Fd FB s z - Fd FB t z)
    ((measurable_Fd hAd s).sub (measurable_Fd hAd t)).aestronglyMeasurable,
    ← lintegral_liftP (fun z : Phase => ENNReal.ofReal |Fd FB s z - Fd FB t z|)]
  refine lintegral_congr_ae ?_
  filter_upwards [lift_ae FB s, lift_ae FB t] with p h1 h2
  show ENNReal.ofReal |Fd FB s (liftP p) - Fd FB t (liftP p)| = _
  rw [h1, h2]

theorem strong_cont (hAd : ReaderBzB2.Admissible F₀ FB) (T : ℝ) (hT : 0 < T)
    (hS : ReaderBzB2.StrongL1On FB T) : ∀ t ∈ Icc 0 T,
    Tendsto (fun s => eLpNorm (fun z => Fd FB s z - Fd FB t z) 1 volume)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  intro t ht
  exact (hS t ht).congr fun s => (eLpNorm_Fd hAd s t).symm

end ClosureBz.DB2Cons

#print axioms ClosureBz.DB2Cons.momentum_conservation
#print axioms ClosureBz.DB2Cons.energy_inequality
#print axioms ClosureBz.DB2Cons.entropy_inequality
#print axioms ClosureBz.DB2Cons.distinct'
#print axioms ClosureBz.DB2Cons.strong_cont
