import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Readings.BoltzmannB2
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BFiber
import Closure.BColl
import Closure.BRenorm
import Closure.ARenorm

/-!
# W20 `B2Renorm` (run 2026-12-09T1828Z, wave 5): reader B2's renormalized equation

Target `renorm_clauseB2`: the renormalized-equation conjunct of `ReaderBzB2.Admissible F0B FB`,
verbatim, with `FB = fun t p => Ft t (liftP p)` and `F0B = fun p => g₀ (liftP p)`, from a frozen
`AdmissibleGlobal f₀ F`, a good representative `Ft` (`hFm`, `hF0`, `hFe`) and `hgf : g₀ =ᵐ f₀`.
For every `β` with `BetaOK β` and every `φ` with `TestOK φ` it gives both `Integrable integrand`
on `(volume.restrict (Ioi 0)).prod Ωμ` and the equation.

## Plan
0. `Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ` (rfl), `M_eq : ReaderBzB2.M = maxwellian` (rfl),
   `volume.restrict (Ioi 0) = volume.restrict (Ici 0)` (`Ioi_ae_eq_Ici`).
1. `renormOf`: `BetaOK β` is the frozen `Renormalization` with `toFun := β` (`0 ≤ C` from the
   bound at `z = 0`). No `ContDiff ℝ 1 β` is available, so measurability of the frozen integrand
   is redone (`measurable_renorm_Ft'`) using `ContinuousOn β (Ici 0)` and
   `ContinuousOn (derivWithin β (Ici 0)) (Ici 0)` composed with `max · 0` (the relative density
   is `≥ 0`). Then `renorm_ae_eq'`: `R_F =ᵐ R_Ft` on nonnegative times (as `Renorm.renorm_ae_eq`).
2. `isTest_of`: `TestOK φ → ReaderBzC.IsTest φ` (same smoothness, periodicity by `congrFun`,
   support constant `max T R`), so `Test.test_of` gives `ψ : KineticTest` with
   `ψ.toFun t (piX x) v = φ t x v` (`t ≥ -1`) and `ψ.transportDerivative t (piX x, v) = Dt φ t x v`
   (`t ≥ 0`, `x ∈ cube`).
3. `transport_eq`: B2's transport term `deriv … + fderiv … x (fun i => v i)` equals reader C's
   `Dt φ t x v` (linearity of the Fréchet derivative on `Fin 3 → ℝ`).
4. `Qreal_lift`: B2's `Qplus`/`Qminus` are definitionally reader A's, so
   `ARenorm.Qplus_toReal`/`Qminus_toReal` give `Qreal (sl FB t x) v = collision (Ft t) (piX x) v`.
5. `bulk_eq`, `bulk_ae_eq`: for `t ≥ 0`, `x ∈ cube`, B2's integrand at `(t,(x,v))` is
   `renormalizedIntegrand Ft b ψ (t, liftP (x,v))`; hence a.e. on `(vol|Ici 0).prod μΩ`.
6. Integrability: frozen `renormalized_integrable` moved to `Ft` (step 1), then pulled back by
   `Torus.measurePreserving_liftST`. Equation: `integral_map`, `map_eq`, step 1; initial term by
   `Torus.integral_liftP` and `hgf`; the frozen `renormalized_equation hA b ψ` closes it.
-/

noncomputable section

namespace ClosureBz.B2Renorm

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal

/-! ### Step 0: identifications -/

theorem Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ := rfl

theorem M_eq (v : ReaderBzB2.Vel) : ReaderBzB2.M v = maxwellian v := rfl

theorem restrict_Ioi_eq : (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) =
    (volume : Measure ℝ).restrict (Ici (0 : ℝ)) :=
  Measure.restrict_congr_set Ioi_ae_eq_Ici

/-! ### Step 1: the renormalization and measurability -/

/-- `BetaOK β` gives the frozen renormalization with the same function. -/
def renormOf (β : ℝ → ℝ) (hβ : ReaderBzB2.BetaOK β) : Renormalization where
  toFun := β
  regular := hβ.1
  at_zero := hβ.2.1
  derivative_bound := by
    obtain ⟨C, hC⟩ := hβ.2.2
    refine ⟨C, ?_, fun z hz => hC z hz⟩
    have h := hC 0 le_rfl
    rw [add_zero, div_one] at h
    exact (abs_nonneg _).trans h

theorem renormOf_toFun (β : ℝ → ℝ) (hβ : ReaderBzB2.BetaOK β) : (renormOf β hβ).toFun = β := rfl

theorem measurable_renorm_Ft' {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (b : Renormalization) (ψ : KineticTest) :
    Measurable (renormalizedIntegrand Ft b ψ) := by
  have hM : Measurable fun p : ℝ × Phase => maxwellian p.2.2 :=
    Pieces.measurable_maxwellian.comp measurable_snd.snd
  have hG : Measurable (fun p : ℝ × Phase => Ft p.1 p.2 / maxwellian p.2.2) := hFm.div hM
  have hG0 : ∀ p : ℝ × Phase, 0 ≤ Ft p.1 p.2 / maxwellian p.2.2 := fun p =>
    div_nonneg (hF0 _ _) (Pieces.maxwellian_pos _).le
  have hmax : Continuous (fun z : ℝ => max z 0) := continuous_id.max continuous_const
  have hmaxm : ∀ z : ℝ, max z 0 ∈ Ici (0 : ℝ) := fun z => le_max_right z 0
  have hbc : Continuous (b.toFun ∘ fun z : ℝ => max z 0) :=
    b.regular.continuousOn.comp_continuous hmax hmaxm
  have hdc : Continuous (derivWithin b.toFun (Ici 0) ∘ fun z : ℝ => max z 0) :=
    (b.regular.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous hmax hmaxm
  have h1 : Measurable (fun p : ℝ × Phase => b.toFun (Ft p.1 p.2 / maxwellian p.2.2)) := by
    have := hbc.measurable.comp hG
    convert this using 1
    funext p
    simp only [Function.comp_apply, max_eq_left (hG0 p)]
  have h2 : Measurable (fun p : ℝ × Phase =>
      derivWithin b.toFun (Ici 0) (Ft p.1 p.2 / maxwellian p.2.2)) := by
    have := hdc.measurable.comp hG
    convert this using 1
    funext p
    simp only [Function.comp_apply, max_eq_left (hG0 p)]
  exact ((hM.mul h1).mul (Renorm.measurable_transport ψ)).add
    ((h2.mul (Renorm.measurable_collision hFm)).mul (Renorm.measurable_test ψ))

theorem renorm_ae_eq' {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (b : Renormalization) (ψ : KineticTest) :
    renormalizedIntegrand F b ψ =ᵐ[(volume : Measure SpaceTimePhase).restrict nonnegativeTimes]
      renormalizedIntegrand Ft b ψ := by
  have hmF : AEMeasurable (renormalizedIntegrand F b ψ)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (Integrable.aestronglyMeasurable (hA.renormalized_integrable b ψ)).aemeasurable
  rw [Renorm.restrict_nonneg_eq] at hmF ⊢
  refine Renorm.ae_eq_of_ae_slices hmF (measurable_renorm_Ft' hFm hF0 b ψ).aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have he := hFe t ht
  filter_upwards [he, gain_ae_eq he, loss_ae_eq he] with z h1 h2 h3
  simp only [renormalizedIntegrand, relativeDensity, collision]
  rw [h1, h2, h3]

/-! ### Step 2: the test function -/

theorem isTest_of {φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ} (hφ : ReaderBzB2.TestOK φ) :
    ReaderBzC.IsTest φ := by
  obtain ⟨hs, hp, ⟨T, hT⟩, ⟨R, hR⟩⟩ := hφ
  refine ⟨hs, fun t x v i => congrFun (hp t x i) v, max T R, fun t x v h => ?_⟩
  rcases h with h | h
  · exact hT t x v (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))
  · exact hR t x v (lt_of_le_of_lt (le_max_right _ _) h)

/-! ### Step 3: the transport term -/

theorem clm_apply_eq_sum (L : ReaderBzB2.Sp →L[ℝ] ℝ) (w : ReaderBzB2.Sp) :
    L w = ∑ i, w i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (w i) : ReaderBzB2.Sp) = w i • (Pi.single i (1 : ℝ) : ReaderBzB2.Sp) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

theorem transport_eq (φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ) (t : ℝ) (x : ReaderBzB2.Sp)
    (v : ReaderBzB2.Vel) :
    deriv (fun s => φ s x v) t + fderiv ℝ (fun y => φ t y v) x (fun i => v i) =
      ReaderBzC.Dt φ t x v := by
  unfold ReaderBzC.Dt
  rw [clm_apply_eq_sum]

/-! ### Step 4: the collision term -/

theorem Qplus_eq (f : ReaderBzB2.Vel → ℝ) (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qplus f v = ReaderBzA.Qplus f v := rfl

theorem Qminus_eq (f : ReaderBzB2.Vel → ℝ) (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qminus f v = ReaderBzA.Qminus f v := rfl

theorem Qreal_lift {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (x : ReaderBzB2.Sp) (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qreal (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (Torus.liftP p)) t x) v =
      collision (Ft t) (Torus.piX x) v := by
  have hm := Renorm.measurable_slice hFm t
  have h1 := ARenorm.Qplus_toReal (hF0 t) hm (Torus.piX x) v
  have h2 := ARenorm.Qminus_toReal (hF0 t) hm (Torus.piX x) v
  show (ReaderBzA.Qplus (fun w => Ft t (Torus.piX x, w)) v).toReal -
    (ReaderBzA.Qminus (fun w => Ft t (Torus.piX x, w)) v).toReal = gain (Ft t) (Torus.piX x) v -
      loss (Ft t) (Torus.piX x) v
  rw [h1, h2]

/-! ### Step 5: the bulk integrand -/

/-- Reader B2's bulk integrand for `F := FB`, `β`, `φ` (the `let integrand` of `Admissible`). -/
def bulkB2 (Ft : Evolution) (β : ℝ → ℝ) (φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ) :
    ℝ × ReaderBzB2.Ph → ℝ := fun p =>
  ReaderBzB2.M p.2.2 * β ((fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p))
      p.1 p.2 / ReaderBzB2.M p.2.2) *
      (deriv (fun s => φ s p.2.1 p.2.2) p.1 +
        fderiv ℝ (fun y => φ p.1 y p.2.2) p.2.1 (fun i => p.2.2 i)) +
    derivWithin β (Ici 0) ((fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p))
      p.1 p.2 / ReaderBzB2.M p.2.2) *
      ReaderBzB2.Qreal (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
        Ft t (ClosureBz.Torus.liftP p)) p.1 p.2.1) p.2.2 * φ p.1 p.2.1 p.2.2

theorem bulk_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ) (ψ : KineticTest)
    (hψ1 : ∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v,
      ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v)
    (hψ2 : ∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
      ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v)
    (b : Renormalization) {t : ℝ} (ht : 0 ≤ t) {x : ReaderBzB2.Sp} (hx : x ∈ ReaderBzC.cube)
    (v : ReaderBzB2.Vel) :
    bulkB2 Ft b.toFun φ (t, (x, v)) = renormalizedIntegrand Ft b ψ (t, Torus.liftP (x, v)) := by
  have hQ := Qreal_lift hFm hF0 t x v
  have hT : ψ.transportDerivative t (Torus.piX x, v) = ReaderBzC.Dt φ t x v := hψ2 t ht x hx v
  have hP : ψ.toFun t (Torus.piX x) v = φ t x v := hψ1 t (by linarith) x v
  have hD := transport_eq φ t x v
  show ReaderBzB2.M v * b.toFun (Ft t (Torus.piX x, v) / ReaderBzB2.M v) *
        (deriv (fun s => φ s x v) t + fderiv ℝ (fun y => φ t y v) x (fun i => v i)) +
      derivWithin b.toFun (Ici 0) (Ft t (Torus.piX x, v) / ReaderBzB2.M v) *
        ReaderBzB2.Qreal (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft t (ClosureBz.Torus.liftP p)) t x) v * φ t x v =
    maxwellian v * b.toFun (Ft t (Torus.piX x, v) / maxwellian v) *
        ψ.transportDerivative t (Torus.piX x, v) +
      derivWithin b.toFun (Ici 0) (Ft t (Torus.piX x, v) / maxwellian v) *
        collision (Ft t) (Torus.piX x) v * ψ.toFun t (Torus.piX x) v
  rw [M_eq, hQ, hT, hP, hD]

theorem bulk_ae_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ) (ψ : KineticTest)
    (hψ1 : ∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v,
      ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v)
    (hψ2 : ∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
      ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v)
    (b : Renormalization) :
    bulkB2 Ft b.toFun φ =ᵐ[((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ]
      fun s => renormalizedIntegrand Ft b ψ (s.1, Torus.liftP s.2) := by
  have h1 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have h2 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.2.1 ∈ ReaderBzC.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae Torus.ae_mem_cube)
  filter_upwards [h1, h2] with s hs1 hs2
  obtain ⟨t, x, v⟩ := s
  exact bulk_eq hFm hF0 φ ψ hψ1 hψ2 b hs1 hs2 v

/-! ### The target -/

theorem renorm_clauseB2 {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ β : ℝ → ℝ, ReaderBzB2.BetaOK β →
      ∀ φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ, ReaderBzB2.TestOK φ →
        let integrand : ℝ × ReaderBzB2.Ph → ℝ := fun p =>
          ReaderBzB2.M p.2.2 * β ((fun (t : ℝ) (p : ReaderBzB2.Ph) =>
              Ft t (ClosureBz.Torus.liftP p)) p.1 p.2 / ReaderBzB2.M p.2.2) *
              (deriv (fun s => φ s p.2.1 p.2.2) p.1 +
                fderiv ℝ (fun y => φ p.1 y p.2.2) p.2.1 (fun i => p.2.2 i)) +
            derivWithin β (Ici 0) ((fun (t : ℝ) (p : ReaderBzB2.Ph) =>
              Ft t (ClosureBz.Torus.liftP p)) p.1 p.2 / ReaderBzB2.M p.2.2) *
              ReaderBzB2.Qreal (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
                Ft t (ClosureBz.Torus.liftP p)) p.1 p.2.1) p.2.2 * φ p.1 p.2.1 p.2.2
        Integrable integrand ((volume.restrict (Ioi 0)).prod ReaderBzB2.Ωμ) ∧
        (∫ p, integrand p ∂((volume.restrict (Ioi 0)).prod ReaderBzB2.Ωμ)) +
          (∫ p, ReaderBzB2.M p.2 * β ((fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p /
            ReaderBzB2.M p.2) * φ 0 p.1 p.2 ∂(ReaderBzB2.Ωμ)) = 0 := by
  intro β hβ φ hφ
  set b := renormOf β hβ with hbdef
  obtain ⟨ψ, hψ1, hψ2⟩ := Test.test_of φ (isTest_of hφ)
  have hmeas := measurable_renorm_Ft' hFm hF0 b ψ
  have hae2 := renorm_ae_eq' hA hFm hF0 hFe b ψ
  have hint : Integrable (renormalizedIntegrand Ft b ψ)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hA.renormalized_integrable b ψ).congr hae2
  have hmp := Torus.measurePreserving_liftST
  have hae := bulk_ae_eq hFm hF0 φ ψ hψ1 hψ2 b
  have hμ : ((volume : Measure ℝ).restrict (Ioi 0)).prod ReaderBzB2.Ωμ =
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ := by
    rw [restrict_Ioi_eq, Ωμ_eq]
  show Integrable (bulkB2 Ft b.toFun φ) ((volume.restrict (Ioi 0)).prod ReaderBzB2.Ωμ) ∧
    (∫ p, bulkB2 Ft b.toFun φ p ∂((volume.restrict (Ioi 0)).prod ReaderBzB2.Ωμ)) +
      (∫ p, ReaderBzB2.M p.2 * b.toFun ((fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)) p /
        ReaderBzB2.M p.2) * φ 0 p.1 p.2 ∂(ReaderBzB2.Ωμ)) = 0
  rw [hμ]
  refine ⟨(hmp.integrable_comp_of_integrable hint).congr hae.symm, ?_⟩
  have hbulk : ∫ p, bulkB2 Ft b.toFun φ p
        ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) =
      ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p := by
    calc _ = ∫ s, renormalizedIntegrand Ft b ψ (s.1, Torus.liftP s.2)
            ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
          integral_congr_ae hae
      _ = ∫ p, renormalizedIntegrand Ft b ψ p
            ∂(Measure.map (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, Torus.liftP q.2))
              (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) :=
          (integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand Ft b ψ p := by
          rw [hmp.map_eq]
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p :=
          integral_congr_ae hae2.symm
  have hI : (∫ p, ReaderBzB2.M p.2 * b.toFun ((fun (p : ReaderBzB2.Ph) =>
        g₀ (ClosureBz.Torus.liftP p)) p / ReaderBzB2.M p.2) * φ 0 p.1 p.2 ∂(ReaderBzB2.Ωμ)) =
      ∫ z, maxwellian z.2 * b.toFun (f₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 := by
    rw [Ωμ_eq]
    calc _ = ∫ p, (fun z : Phase => maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) *
              ψ.toFun 0 z.1 z.2) (Torus.liftP p) ∂(ReaderBzC.μΩ) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          have hP : ψ.toFun 0 (Torus.piX p.1) p.2 = φ 0 p.1 p.2 := hψ1 0 (by norm_num) p.1 p.2
          simp only [M_eq, Torus.liftP, hP]
      _ = ∫ z, maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 :=
          Torus.integral_liftP (fun z : Phase => maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) *
            ψ.toFun 0 z.1 z.2)
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hgf] with z hz
          rw [hz]
  rw [hbulk, hI]
  exact hA.renormalized_equation b ψ

end ClosureBz.B2Renorm

#print axioms ClosureBz.B2Renorm.Ωμ_eq
#print axioms ClosureBz.B2Renorm.measurable_renorm_Ft'
#print axioms ClosureBz.B2Renorm.renorm_ae_eq'
#print axioms ClosureBz.B2Renorm.isTest_of
#print axioms ClosureBz.B2Renorm.transport_eq
#print axioms ClosureBz.B2Renorm.Qreal_lift
#print axioms ClosureBz.B2Renorm.bulk_eq
#print axioms ClosureBz.B2Renorm.bulk_ae_eq
#print axioms ClosureBz.B2Renorm.renorm_clauseB2
