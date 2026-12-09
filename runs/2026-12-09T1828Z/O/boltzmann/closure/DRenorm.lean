import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BRenorm
import Closure.ATorus
import Closure.ARenorm

/-!
# W15 `DRenorm` (run 2026-12-09T1828Z, wave 4): reader A ⇒ frozen, renormalized fields

Targets (brief `BRIEF_WAVE4.md`, section W15):
* `extend_renorm` (S9b): every frozen `b : Renormalization` is the restriction to `[0,∞)` of a
  reader-A admissible `β`, with `deriv β = derivWithin b (Ici 0)` on `[0,∞)`.
* `test_of_kinetic`: every frozen `ψ : KineticTest` lifts to a reader-A admissible test.
* `renormalized_integrable`, `renormalized_equation`: the two `AdmissibleGlobal` fields for
  `Fd = fun t z => FA t (torusRepresentative z.1) z.2` and `f0d = fun z => F₀ (torusRepresentative z.1) z.2`.

## Plan
1. `extend_renorm`: `d := derivWithin b (Ici 0)` is continuous on `[0,∞)` (`ContDiffOn` of order 1,
   `uniqueDiffOn_Ici`), so `g z := d (max z 0)` is continuous on `ℝ`. Set `β u := ∫ 0..u, g`. FTC-1
   (`Continuous.integral_hasStrictDerivAt`) gives `β' = g` (so `β ∈ C¹`, `β 0 = 0`, the bound from
   `b.derivative_bound`); FTC-2 on `[0,z]` (`integral_eq_sub_of_hasDerivAt_of_le`, `b` differentiable at
   interior points with derivative `d`) gives `β z = b z - b 0 = b z`.
2. `test_of_kinetic`: smoothness is `ψ.regular`; periodicity is `torusProjection_add_lat`; support
   with `T = R = R₀ + 1`.
3. Pointwise (`bulkD_eq`): for `t ≥ 0`, `x ∈ cube`, reader A's bulk for `FA, β, φ := lift ψ` at
   `(t,(x,v))` equals `renormalizedIntegrand Fd b ψ (t, liftA (x,v))`: `Fd t (proj x, ·) = FA t x`
   (`repr_proj`), `M_eq`, `Qplus_toReal`, `Qminus_toReal` (fibers of `Fd t`, nonnegative and
   measurable), `β = b` and `β' = derivWithin b` at `G ≥ 0`, transport derivative = `dt + vgradx`
   (linearity of `fderiv`, `repr_proj`). Hence a.e. on `μST (Ici 0)` (`bulkD_ae_eq`).
4. Measurability: `Ft t z := max (Fd t z) 0` is jointly measurable and nonnegative everywhere, and
   `Test.renorm_of β` gives `b'` with `b'.toFun = β`; `Renorm.measurable_renorm_Ft` makes
   `renormalizedIntegrand Ft b' ψ` measurable, and it equals `renormalizedIntegrand Fd b ψ` on
   nonnegative times. So the latter is a.e.-strongly measurable on `volume.restrict nonnegativeTimes`.
5. Reader A's `RenormalizedEq F₀ FA β φ` (clause II): integrability of the bulk transports through
   `measurePreserving_liftAST (Ici 0)` (`integrable_map_measure`, `restrict_nonneg_eq`) to
   `renormalized_integrable`; `integral_map` gives `∫ bulk = ∫_{t≥0} R`; the initial term is
   `H ∘ liftA` (periodicity of `F₀`, `β = b` on `[0,∞)`), and `integral_liftA` closes
   `renormalized_equation`.
-/

noncomputable section

namespace ClosureBz.DRenorm

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal Topology

/-! ### The descended objects -/

abbrev Fd (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2

abbrev f0d (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) : Density :=
  fun (z : Phase) => F₀ (torusRepresentative z.1) z.2

theorem Fd_proj {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}
    (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ} (ht : 0 ≤ t) (x v : ReaderBzA.E) :
    Fd FA t (torusProjection x, v) = FA t x v :=
  ARenorm.periodic_rep (hAd.2.2.1 t ht v) x

theorem f0d_proj {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} (hD : ReaderBzA.AdmissibleDatum F₀)
    (x v : ReaderBzA.E) : f0d F₀ (torusProjection x, v) = F₀ x v :=
  ARenorm.periodic_rep (hD.2.2.1 v) x

/-! ### Step 1: extension of a frozen renormalization (S9b) -/

theorem extend_renorm (b : Renormalization) :
    ∃ β : ℝ → ℝ, ReaderBzA.AdmissibleBeta β ∧ (∀ z, 0 ≤ z → β z = b.toFun z) ∧
      ∀ z, 0 ≤ z → deriv β z = derivWithin b.toFun (Ici 0) z := by
  have hdc : ContinuousOn (derivWithin b.toFun (Ici 0)) (Ici 0) :=
    b.regular.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  set g : ℝ → ℝ := fun z => derivWithin b.toFun (Ici 0) (max z 0) with hg
  have hgc : Continuous g :=
    hdc.comp_continuous (continuous_id.max continuous_const)
      (fun z => mem_Ici.2 (le_max_right _ _))
  have hgz : ∀ z, 0 ≤ z → g z = derivWithin b.toFun (Ici 0) z := fun z hz => by
    simp only [hg, max_eq_left hz]
  set β : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, g x with hβ
  have hβd : ∀ u, HasDerivAt β (g u) u := fun u => (hgc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hderiv : ∀ u, deriv β u = g u := fun u => (hβd u).deriv
  have hβb : ∀ z, 0 ≤ z → β z = b.toFun z := by
    intro z hz
    have hcont : ContinuousOn b.toFun (Icc 0 z) := b.regular.continuousOn.mono Icc_subset_Ici_self
    have hder : ∀ x ∈ Ioo 0 z, HasDerivAt b.toFun (g x) x := by
      intro x hx
      have hn : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx.1
      have hdiff : DifferentiableAt ℝ b.toFun x :=
        (b.regular.differentiableOn one_ne_zero x (mem_Ici.2 hx.1.le)).differentiableAt hn
      rw [hgz x hx.1.le, derivWithin_of_mem_nhds hn]
      exact hdiff.hasDerivAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hcont hder
      (hgc.intervalIntegrable 0 z)
    simp only [hβ, h, b.at_zero, sub_zero]
  refine ⟨β, ⟨?_, ?_, ?_⟩, hβb, fun z hz => by rw [hderiv, hgz z hz]⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun u => (hβd u).differentiableAt, ?_⟩
    have : deriv β = g := funext hderiv
    rw [this]
    exact hgc
  · simp [hβ]
  · obtain ⟨C, -, hC⟩ := b.derivative_bound
    exact ⟨C, fun z hz => by rw [hderiv, hgz z hz]; exact hC z (mem_Ici.2 hz)⟩

/-! ### Step 2: lifting a frozen kinetic test -/

/-- The lift of a frozen kinetic test to `ℝ × (ℝ³ × ℝ³)`. -/
def phiK (ψ : KineticTest) : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ :=
  fun p => ψ.toFun p.1 (torusProjection p.2.1) p.2.2

theorem test_of_kinetic (ψ : KineticTest) :
    ReaderBzA.AdmissibleTest
      (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) => ψ.toFun p.1 (torusProjection p.2.1) p.2.2) := by
  obtain ⟨R, -, hR⟩ := ψ.compact_time_velocity
  refine ⟨ψ.regular, fun t v k x => ?_, R + 1, R + 1, fun t x v h => ?_⟩
  · show ψ.toFun t (torusProjection (x + ReaderBzA.lat k)) v = ψ.toFun t (torusProjection x) v
    rw [ATorus.torusProjection_add_lat]
  · show ψ.toFun t (torusProjection x) v = 0
    apply hR
    rcases h with h | h
    · left
      exact lt_of_lt_of_le (by linarith) (h.trans (le_abs_self t))
    · right
      linarith

/-! ### Step 3: reader A's bulk is the frozen integrand -/

/-- Reader A's bulk integrand (as in `ReaderBzA.RenormalizedEq`). -/
def bulkD (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) (β : ℝ → ℝ)
    (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ := fun p =>
  ReaderBzA.M p.2.2 * β (ReaderBzA.G (FA p.1 p.2.1) p.2.2) *
      (ReaderBzA.dt φ p + ReaderBzA.vgradx φ p) +
    deriv β (ReaderBzA.G (FA p.1 p.2.1) p.2.2) *
      ((ReaderBzA.Qplus (FA p.1 p.2.1) p.2.2).toReal -
        (ReaderBzA.Qminus (FA p.1 p.2.1) p.2.2).toReal) * φ p

/-- Reader A's initial integrand (as in `ReaderBzA.RenormalizedEq`). -/
def initD (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ) (β : ℝ → ℝ)
    (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) : ReaderBzA.E × ReaderBzA.E → ℝ := fun q =>
  ReaderBzA.M q.2 * β (F₀ q.1 q.2 / ReaderBzA.M q.2) * φ (0, q)

theorem renormEq_iff (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ)
    (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) (β : ℝ → ℝ)
    (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) :
    ReaderBzA.RenormalizedEq F₀ FA β φ ↔
      Integrable (bulkD FA β φ) (ReaderBzA.μST (Ici 0)) ∧ Integrable (initD F₀ β φ) ReaderBzA.μΩ ∧
        (∫ p, bulkD FA β φ p ∂(ReaderBzA.μST (Ici 0))) + (∫ q, initD F₀ β φ q ∂(ReaderBzA.μΩ)) = 0 :=
  Iff.rfl

theorem measurable_Fd_slice {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA) (t : ℝ) :
    Measurable (Fd FA t) :=
  hAd.1.comp (measurable_const.prodMk
    ((ATorus.measurable_reprA.comp measurable_fst).prodMk measurable_snd))

theorem bulkD_eq {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}
    (hAd : ReaderBzA.Admissible F₀ FA) (b : Renormalization) {β : ℝ → ℝ}
    (hβb : ∀ z, 0 ≤ z → β z = b.toFun z)
    (hβd : ∀ z, 0 ≤ z → deriv β z = derivWithin b.toFun (Ici 0) z)
    (ψ : KineticTest) {t : ℝ} (ht : 0 ≤ t) {x : ReaderBzA.E} (hx : x ∈ ReaderBzA.cube)
    (v : ReaderBzA.E) :
    bulkD FA β (phiK ψ) (t, (x, v)) =
      renormalizedIntegrand (Fd FA) b ψ (t, ATorus.liftA (x, v)) := by
  have hm : Measurable (Fd FA t) := measurable_Fd_slice hAd t
  have h0 : ∀ z, 0 ≤ Fd FA t z := fun z => hAd.2.1 t ht _ _
  have hpt : ∀ w, Fd FA t (torusProjection x, w) = FA t x w := fun w => by
    show FA t (torusRepresentative (torusProjection x)) w = FA t x w
    rw [ATorus.repr_proj hx]
  have hslice : (fun w => Fd FA t (torusProjection x, w)) = FA t x := funext hpt
  have hQp : (ReaderBzA.Qplus (FA t x) v).toReal = gain (Fd FA t) (torusProjection x) v := by
    have h := ARenorm.Qplus_toReal h0 hm (torusProjection x) v
    rw [hslice] at h
    exact h
  have hQm : (ReaderBzA.Qminus (FA t x) v).toReal = loss (Fd FA t) (torusProjection x) v := by
    have h := ARenorm.Qminus_toReal h0 hm (torusProjection x) v
    rw [hslice] at h
    exact h
  have hG : ReaderBzA.G (FA t x) v = Fd FA t (torusProjection x, v) / maxwellian v := by
    unfold ReaderBzA.G
    rw [ARenorm.M_eq, hpt]
  have hG0 : 0 ≤ Fd FA t (torusProjection x, v) / maxwellian v :=
    div_nonneg (h0 _) (Pieces.maxwellian_pos v).le
  have hT : ψ.transportDerivative t (torusProjection x, v) =
      ReaderBzA.dt (phiK ψ) (t, (x, v)) + ReaderBzA.vgradx (phiK ψ) (t, (x, v)) := by
    show fderiv ℝ (fun p : LiftedSpaceTimePhase => ψ.toFun p.1 (torusProjection p.2.1) p.2.2)
        (t, torusRepresentative (torusProjection x), v) (1, v, 0) = _
    rw [ATorus.repr_proj hx]
    unfold ReaderBzA.dt ReaderBzA.vgradx phiK
    rw [← map_add]
    congr 1
    simp
  show ReaderBzA.M v * β (ReaderBzA.G (FA t x) v) *
      (ReaderBzA.dt (phiK ψ) (t, (x, v)) + ReaderBzA.vgradx (phiK ψ) (t, (x, v))) +
    deriv β (ReaderBzA.G (FA t x) v) *
      ((ReaderBzA.Qplus (FA t x) v).toReal - (ReaderBzA.Qminus (FA t x) v).toReal) *
        phiK ψ (t, (x, v)) =
    maxwellian v * b.toFun (Fd FA t (torusProjection x, v) / maxwellian v) *
      ψ.transportDerivative t (torusProjection x, v) +
    derivWithin b.toFun (Ici 0) (Fd FA t (torusProjection x, v) / maxwellian v) *
      (gain (Fd FA t) (torusProjection x) v - loss (Fd FA t) (torusProjection x) v) *
        ψ.toFun t (torusProjection x) v
  rw [hG, ARenorm.M_eq, hβb _ hG0, hβd _ hG0, hQp, hQm, hT]
  rfl

theorem bulkD_ae_eq {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ} {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ}
    (hAd : ReaderBzA.Admissible F₀ FA) (b : Renormalization) {β : ℝ → ℝ}
    (hβb : ∀ z, 0 ≤ z → β z = b.toFun z)
    (hβd : ∀ z, 0 ≤ z → deriv β z = derivWithin b.toFun (Ici 0) z) (ψ : KineticTest) :
    bulkD FA β (phiK ψ) =ᵐ[ReaderBzA.μST (Ici 0)]
      fun s => renormalizedIntegrand (Fd FA) b ψ (s.1, ATorus.liftA s.2) := by
  unfold ReaderBzA.μST ReaderBzA.μΩ
  have h1 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod
      (ReaderBzA.μT.prod (volume : Measure ReaderBzA.E))), s.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have h2 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod
      (ReaderBzA.μT.prod (volume : Measure ReaderBzA.E))), s.2.1 ∈ ReaderBzA.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ATorus.ae_mem_cubeA)
  filter_upwards [h1, h2] with s hs1 hs2
  obtain ⟨t, x, v⟩ := s
  exact bulkD_eq hAd b hβb hβd ψ hs1 hs2 v

/-! ### Step 4: measurability of the frozen integrand on nonnegative times -/

/-- A nonnegative, jointly measurable version of `Fd`, equal to it at every `t ≥ 0`. -/
def FtD (FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ) : Evolution :=
  fun t z => max (Fd FA t z) 0

theorem measurable_FtD {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA) :
    Measurable (Function.uncurry (FtD FA)) := by
  have h : Measurable (fun p : ℝ × Phase => FA p.1 (torusRepresentative p.2.1) p.2.2) :=
    hAd.1.comp (measurable_fst.prodMk
      ((ATorus.measurable_reprA.comp measurable_snd.fst).prodMk measurable_snd.snd))
  exact h.max measurable_const

theorem FtD_eq {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA) {t : ℝ}
    (ht : 0 ≤ t) : FtD FA t = Fd FA t :=
  funext fun _ => max_eq_left (hAd.2.1 t ht _ _)

theorem aesm_renorm {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA)
    (b : Renormalization) {β : ℝ → ℝ} (hβ : ReaderBzA.AdmissibleBeta β)
    (hβb : ∀ z, 0 ≤ z → β z = b.toFun z)
    (hβd : ∀ z, 0 ≤ z → deriv β z = derivWithin b.toFun (Ici 0) z) (ψ : KineticTest) :
    AEStronglyMeasurable (renormalizedIntegrand (Fd FA) b ψ)
      (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod (volume : Measure Phase)) := by
  obtain ⟨hβc, hβ0, hC⟩ := hβ
  obtain ⟨b', rfl, hb'⟩ := Test.renorm_of β hβc hβ0 hC
  have hmeas := Renorm.measurable_renorm_Ft (measurable_FtD hAd)
    (fun t z => le_max_right _ _) b' hβc hb' ψ
  refine hmeas.aestronglyMeasurable.congr ?_
  rw [← Renorm.restrict_nonneg_eq, Filter.EventuallyEq,
    ae_restrict_iff' (show MeasurableSet nonnegativeTimes from
      measurableSet_Ici.prod MeasurableSet.univ)]
  refine Eventually.of_forall fun p hp => ?_
  have ht : 0 ≤ p.1 := hp.1
  have hy0 : 0 ≤ Fd FA p.1 p.2 / maxwellian p.2.2 :=
    div_nonneg (hAd.2.1 _ ht _ _) (Pieces.maxwellian_pos _).le
  simp only [renormalizedIntegrand, relativeDensity]
  rw [FtD_eq hAd ht, hβb _ hy0, hb' _ hy0, hβd _ hy0]

/-! ### Step 5: the two fields -/

theorem renormalized_integrable {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ β φ, IntegrableOn
      (renormalizedIntegrand (fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2) β φ)
      nonnegativeTimes := by
  intro b ψ
  obtain ⟨β, hβ, hβb, hβd⟩ := extend_renorm b
  have hII : ReaderBzA.ClauseII F₀ FA := hAd.2.2.2.2.1
  have hRE := (renormEq_iff F₀ FA β (phiK ψ)).1 (hII.2 β hβ (phiK ψ) (test_of_kinetic ψ))
  have hae := bulkD_ae_eq hAd b hβb hβd ψ
  have hRm := aesm_renorm hAd b hβ hβb hβd ψ
  have hmp := ATorus.measurePreserving_liftAST (Ici (0 : ℝ))
  show Integrable (renormalizedIntegrand (Fd FA) b ψ)
    ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes)
  rw [Renorm.restrict_nonneg_eq, ← hmp.map_eq]
  refine (integrable_map_measure ?_ hmp.measurable.aemeasurable).2 ?_
  · rw [hmp.map_eq]
    exact hRm
  · exact hRE.1.congr hae

theorem renormalized_equation {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hD : ReaderBzA.AdmissibleDatum F₀)
    (hAd : ReaderBzA.Admissible F₀ FA) :
    ∀ β : Renormalization, ∀ φ : KineticTest,
      (∫ p in nonnegativeTimes, renormalizedIntegrand
          (fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2) β φ p) +
        (∫ z, maxwellian z.2 *
          β.toFun ((fun (z : Phase) => F₀ (torusRepresentative z.1) z.2) z / maxwellian z.2) *
            φ.toFun 0 z.1 z.2) = 0 := by
  intro b ψ
  obtain ⟨β, hβ, hβb, hβd⟩ := extend_renorm b
  have hII : ReaderBzA.ClauseII F₀ FA := hAd.2.2.2.2.1
  have hRE := (renormEq_iff F₀ FA β (phiK ψ)).1 (hII.2 β hβ (phiK ψ) (test_of_kinetic ψ))
  have hae := bulkD_ae_eq hAd b hβb hβd ψ
  have hRm := aesm_renorm hAd b hβ hβb hβd ψ
  have hmp := ATorus.measurePreserving_liftAST (Ici (0 : ℝ))
  have hRm' : AEStronglyMeasurable (renormalizedIntegrand (Fd FA) b ψ)
      (Measure.map (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => (q.1, ATorus.liftA q.2))
        (ReaderBzA.μST (Ici 0))) := by
    rw [hmp.map_eq]
    exact hRm
  have hbulk : (∫ p in nonnegativeTimes, renormalizedIntegrand (Fd FA) b ψ p) =
      ∫ p, bulkD FA β (phiK ψ) p ∂(ReaderBzA.μST (Ici 0)) := by
    rw [Renorm.restrict_nonneg_eq, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hRm']
    exact (integral_congr_ae hae).symm
  have hfun : initD F₀ β (phiK ψ) = fun q =>
      (fun z : Phase => maxwellian z.2 * b.toFun (f0d F₀ z / maxwellian z.2) *
        ψ.toFun 0 z.1 z.2) (ATorus.liftA q) := by
    funext q
    obtain ⟨x, v⟩ := q
    show ReaderBzA.M v * β (F₀ x v / ReaderBzA.M v) * ψ.toFun 0 (torusProjection x) v =
      maxwellian v * b.toFun (f0d F₀ (torusProjection x, v) / maxwellian v) *
        ψ.toFun 0 (torusProjection x) v
    rw [ARenorm.M_eq, f0d_proj hD,
      hβb _ (div_nonneg (hD.2.1 x v) (Pieces.maxwellian_pos v).le)]
  have hinit : (∫ q, initD F₀ β (phiK ψ) q ∂(ReaderBzA.μΩ)) =
      ∫ z, maxwellian z.2 * b.toFun (f0d F₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 := by
    rw [hfun, ATorus.integral_liftA]
  show (∫ p in nonnegativeTimes, renormalizedIntegrand (Fd FA) b ψ p) +
    (∫ z, maxwellian z.2 * b.toFun (f0d F₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2) = 0
  rw [hbulk, ← hinit]
  exact hRE.2.2

end ClosureBz.DRenorm

#print axioms ClosureBz.DRenorm.Fd_proj
#print axioms ClosureBz.DRenorm.f0d_proj
#print axioms ClosureBz.DRenorm.extend_renorm
#print axioms ClosureBz.DRenorm.test_of_kinetic
#print axioms ClosureBz.DRenorm.bulkD_eq
#print axioms ClosureBz.DRenorm.renormalized_integrable
#print axioms ClosureBz.DRenorm.renormalized_equation
