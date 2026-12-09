import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BFiber
import Closure.BColl

/-!
# W7b `BRenorm` (run 2026-12-09T1828Z, wave 2): reader C's renormalized weak formulation

Target `renorm_clause`: reader C's renormalized-weak-formulation conjunct of `IsAdmissible`, with
`F := Fl = fun t p => Ft t (liftP p)` and `F0 := F0l = fun p => g₀ (liftP p)`, from a frozen
`AdmissibleGlobal f₀ F`, a good representative `Ft` (`hFm`, `hF0`, `hFe`) and `hgf : g₀ =ᵐ f₀`.

## Plan
Fix `β, φ`. `Test.renorm_of` gives `b : Renormalization` with `b.toFun = β` (substituted) and
`derivWithin b.toFun (Ici 0) z = deriv β z` for `z ≥ 0`; `Test.test_of` gives `ψ : KineticTest`
with `ψ.toFun t (piX x) v = φ t x v` (`t ≥ -1`) and `ψ.transportDerivative t (piX x, v) = Dt φ t x v`
(`t ≥ 0`, `x ∈ cube`). Write `R_F := renormalizedIntegrand F b ψ`, `R_Ft := renormalizedIntegrand Ft b ψ`.

1. (`Qreal_lift`) For every `t x v`: `Qreal (Fl t) (x, v) = collision (Ft t) (piX x) v`, with no
   integrability hypothesis: for a nonnegative measurable fiber, the Bochner integral equals
   `toReal` of the lintegral (`integral_eq_lintegral_of_nonneg_ae`; both are `0` when it diverges),
   and `Fiber.gainQ_eq`, `Fiber.lossQ_eq` identify reader C's `gainQ`, `lossQ` with those lintegrals.
   So the frozen `collision_fibers` clause is not needed.
2. (`reader_integrand_eq`) For `t ≥ 0`, `x ∈ cube`: reader C's integrand at `(t,(x,v))` equals
   `R_Ft (t, liftP (x,v))` (`Mx_eq`, step 1, the two `ψ` identities, `derivWithin = deriv` at
   `relativeDensity Ft ≥ 0`). Hence (`reader_ae_eq`) a.e. on `(volume.restrict (Ici 0)).prod μΩ`.
3. (`measurable_renorm_Ft`) `R_Ft` is measurable (`Ft` jointly measurable; gain/loss via
   `StronglyMeasurable.integral_prod_right'`; test function and its transport derivative via
   continuity of the lift and of `fderiv`; `deriv β` continuous).
4. (`renorm_ae_eq`) `R_F =ᵐ R_Ft` on `volume.restrict nonnegativeTimes = (vol|Ici 0).prod vol`, by
   `ae_eq_of_ae_slices`: AE-measurability of `R_F` from `renormalized_integrable`, of `R_Ft` from 3,
   slices for `t ≥ 0` from `hFe t`, `gain_ae_eq`, `loss_ae_eq`.
5. Space-time integral: `∫ reader = ∫ R_Ft ∘ liftST = ∫ R_Ft ∂(map liftST _) = ∫ R_Ft ∂ν = ∫ R_F ∂ν`
   (`integral_map`, `measurePreserving_liftST.map_eq`, step 4).
6. Initial term: pointwise equal to `H ∘ liftP` (`Mx_eq`, `ψ` at `t = 0`), `integral_liftP`, then
   `hgf`. Then the frozen `renormalized_equation hA b ψ` closes the goal.
-/

noncomputable section

namespace ClosureBz.Renorm

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal

/-! ### General tool -/

theorem ae_eq_of_ae_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f g : α × β → ℝ}
    (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) : f =ᵐ[μ.prod ν] g := by
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2 ?_
    filter_upwards [h, h1, h2] with a ha h1a h2a
    filter_upwards [ha, h1a, h2a] with b hb h1b h2b
    rw [← h1b, ← h2b, hb]
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

theorem restrict_nonneg_eq : (volume : Measure SpaceTimePhase).restrict nonnegativeTimes =
    ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod (volume : Measure Phase) := by
  rw [nonnegativeTimes, ← Measure.restrict_univ (μ := (volume : Measure Phase)),
    Measure.prod_restrict]
  rfl

/-! ### Measurability -/

theorem measurable_slice {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (t : ℝ) :
    Measurable (Ft t) :=
  hFm.comp (measurable_const.prodMk measurable_id)

theorem measurable_rep :
    Measurable (fun p : ℝ × Phase =>
      ((p.1, torusRepresentative p.2.1, p.2.2) : LiftedSpaceTimePhase)) :=
  measurable_fst.prodMk (((WithLp.measurable_toLp 2 _).comp
    (Torus.measurable_repX.comp measurable_snd.fst)).prodMk measurable_snd.snd)

theorem measurable_test (ψ : KineticTest) :
    Measurable (fun p : ℝ × Phase => ψ.toFun p.1 p.2.1 p.2.2) := by
  have e : (fun p : ℝ × Phase => ψ.toFun p.1 p.2.1 p.2.2) =
      (fun q : LiftedSpaceTimePhase => ψ.toFun q.1 (torusProjection q.2.1) q.2.2) ∘
        (fun p : ℝ × Phase => ((p.1, torusRepresentative p.2.1, p.2.2) : LiftedSpaceTimePhase)) := by
    funext p
    simp only [Function.comp_apply, Torus.torusRepresentative_eq, Torus.torusProjection_eq,
      Torus.piX_repX]
  rw [e]
  exact ψ.regular.continuous.measurable.comp measurable_rep

theorem measurable_transport (ψ : KineticTest) :
    Measurable (fun p : ℝ × Phase => ψ.transportDerivative p.1 p.2) := by
  have hc := ψ.regular.continuous_fderiv_apply (by simp)
  have hm : Measurable (fun p : ℝ × Phase =>
      (((p.1, torusRepresentative p.2.1, p.2.2) : LiftedSpaceTimePhase),
        ((1, p.2.2, 0) : LiftedSpaceTimePhase))) :=
    measurable_rep.prodMk (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const))
  exact hc.measurable.comp hm

theorem measurable_gain {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun p : ℝ × Phase => gain (Ft p.1) p.2.1 p.2.2) := by
  have hk : Continuous (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2) := by
    unfold collisionKernel normalComponent; fun_prop
  have hL : Continuous (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      scatterLeft c.1.2.2 c.2.1 c.2.2) := by
    unfold scatterLeft normalComponent; fun_prop
  have hR : Continuous (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      scatterRight c.1.2.2 c.2.1 c.2.2) := by
    unfold scatterRight normalComponent; fun_prop
  have hH : Measurable (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2 * Ft c.1.1 (c.1.2.1, scatterLeft c.1.2.2 c.2.1 c.2.2) *
        Ft c.1.1 (c.1.2.1, scatterRight c.1.2.2 c.2.1 c.2.2)) := by
    refine (hk.measurable.mul ?_).mul ?_
    · exact hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hL.measurable))
    · exact hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hR.measurable))
  exact (hH.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Velocity).prod sphereArea)).measurable

theorem measurable_loss {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun p : ℝ × Phase => loss (Ft p.1) p.2.1 p.2.2) := by
  have hk : Continuous (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2) := by
    unfold collisionKernel normalComponent; fun_prop
  have hH : Measurable (fun c : (ℝ × Phase) × (Velocity × Sphere) =>
      collisionKernel c.1.2.2 c.2.1 c.2.2 * Ft c.1.1 (c.1.2.1, c.1.2.2) *
        Ft c.1.1 (c.1.2.1, c.2.1)) := by
    refine (hk.measurable.mul ?_).mul ?_
    · exact hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        measurable_fst.snd.snd))
    · exact hFm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        measurable_snd.fst))
  exact (hH.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Velocity).prod sphereArea)).measurable

theorem measurable_collision {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun p : ℝ × Phase => collision (Ft p.1) p.2.1 p.2.2) :=
  (measurable_gain hFm).sub (measurable_loss hFm)

theorem renorm_Ft_eq {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (b : Renormalization)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z) (ψ : KineticTest) :
    renormalizedIntegrand Ft b ψ = fun p => maxwellian p.2.2 *
      b.toFun (Ft p.1 p.2 / maxwellian p.2.2) * ψ.transportDerivative p.1 p.2 +
      deriv b.toFun (Ft p.1 p.2 / maxwellian p.2.2) * collision (Ft p.1) p.2.1 p.2.2 *
        ψ.toFun p.1 p.2.1 p.2.2 := by
  funext p
  simp only [renormalizedIntegrand, relativeDensity]
  rw [hb _ (div_nonneg (hF0 _ _) (Pieces.maxwellian_pos _).le)]

theorem measurable_renorm_Ft {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (b : Renormalization) (hβ : ContDiff ℝ 1 b.toFun)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z) (ψ : KineticTest) :
    Measurable (renormalizedIntegrand Ft b ψ) := by
  rw [renorm_Ft_eq hF0 b hb ψ]
  have hM : Measurable fun p : ℝ × Phase => maxwellian p.2.2 :=
    Pieces.measurable_maxwellian.comp measurable_snd.snd
  have hG : Measurable (fun p : ℝ × Phase => Ft p.1 p.2 / maxwellian p.2.2) := hFm.div hM
  exact ((hM.mul (hβ.continuous.measurable.comp hG)).mul (measurable_transport ψ)).add
    ((((hβ.continuous_deriv le_rfl).measurable.comp hG).mul (measurable_collision hFm)).mul
      (measurable_test ψ))

/-! ### Step 4: `R_F =ᵐ R_Ft` on nonnegative times -/

theorem renorm_ae_eq {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (b : Renormalization) (hβ : ContDiff ℝ 1 b.toFun)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z) (ψ : KineticTest) :
    renormalizedIntegrand F b ψ =ᵐ[(volume : Measure SpaceTimePhase).restrict nonnegativeTimes]
      renormalizedIntegrand Ft b ψ := by
  have hmF : AEMeasurable (renormalizedIntegrand F b ψ)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (Integrable.aestronglyMeasurable (hA.renormalized_integrable b ψ)).aemeasurable
  rw [restrict_nonneg_eq] at hmF ⊢
  refine ae_eq_of_ae_slices hmF (measurable_renorm_Ft hFm hF0 b hβ hb ψ).aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have he := hFe t ht
  filter_upwards [he, gain_ae_eq he, loss_ae_eq he] with z h1 h2 h3
  simp only [renormalizedIntegrand, relativeDensity, collision]
  rw [h1, h2, h3]

/-! ### Step 1: reader C's `Qreal` of the lift is the frozen `collision` -/

theorem integral_fiber_eq {f : Velocity × Sphere → ℝ} (h0 : ∀ q, 0 ≤ f q) (hm : Measurable f) :
    ∫ q, f q ∂((volume : Measure Velocity).prod sphereArea) =
      (∫⁻ q, ENNReal.ofReal (f q) ∂((volume : Measure Velocity).prod sphereArea)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable

theorem Qreal_lift {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (x : ReaderBzC.Xs) (v : ReaderBzC.Vel) :
    ReaderBzC.Qreal (fun p => Ft t (Torus.liftP p)) (x, v) = collision (Ft t) (Torus.piX x) v := by
  have hf := hF0 t
  have hm := measurable_slice hFm t
  set xb : Position := Torus.piX x with hxb
  have hk : Continuous (fun q : Velocity × Sphere => collisionKernel v q.1 q.2) := by
    unfold collisionKernel normalComponent; fun_prop
  have hL : Continuous (fun q : Velocity × Sphere => scatterLeft v q.1 q.2) := by
    unfold scatterLeft normalComponent; fun_prop
  have hR : Continuous (fun q : Velocity × Sphere => scatterRight v q.1 q.2) := by
    unfold scatterRight normalComponent; fun_prop
  have hgm : Measurable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
      Ft t (xb, scatterLeft v q.1 q.2) * Ft t (xb, scatterRight v q.1 q.2)) :=
    (hk.measurable.mul (hm.comp (measurable_const.prodMk hL.measurable))).mul
      (hm.comp (measurable_const.prodMk hR.measurable))
  have hlm : Measurable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
      Ft t (xb, v) * Ft t (xb, q.1)) :=
    (hk.measurable.mul measurable_const).mul (hm.comp (measurable_const.prodMk measurable_fst))
  have hg0 : ∀ q : Velocity × Sphere, 0 ≤ collisionKernel v q.1 q.2 *
      Ft t (xb, scatterLeft v q.1 q.2) * Ft t (xb, scatterRight v q.1 q.2) := fun q =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf _)) (hf _)
  have hl0 : ∀ q : Velocity × Sphere, 0 ≤ collisionKernel v q.1 q.2 *
      Ft t (xb, v) * Ft t (xb, q.1) := fun q =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf _)) (hf _)
  have e : (fun p : ReaderBzC.Xs × ReaderBzC.Vel => Ft t (Torus.liftP p)) =
      (fun p => Ft t ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)) := rfl
  rw [e]
  unfold ReaderBzC.Qreal collision gain loss
  rw [Fiber.gainQ_eq (Ft t) hf x v, Fiber.lossQ_eq (Ft t) hf hm x v,
    integral_fiber_eq hg0 hgm, integral_fiber_eq hl0 hlm]
  rfl

/-! ### Step 2: pointwise and a.e. identification of the integrands -/

theorem reader_integrand_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ) (ψ : KineticTest)
    (hψ1 : ∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v,
      ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v)
    (hψ2 : ∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
      ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v)
    (b : Renormalization)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z)
    (s : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel)) (hs1 : 0 ≤ s.1) (hs2 : s.2.1 ∈ ReaderBzC.cube) :
    (ReaderBzC.Mx s.2.2 * b.toFun (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
          Ft t (Torus.liftP p)) s.1) s.2) * ReaderBzC.Dt φ s.1 s.2.1 s.2.2 +
        deriv b.toFun (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
          Ft t (Torus.liftP p)) s.1) s.2) *
          ReaderBzC.Qreal ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (Torus.liftP p)) s.1) s.2 * φ s.1 s.2.1 s.2.2) =
      renormalizedIntegrand Ft b ψ (s.1, Torus.liftP s.2) := by
  obtain ⟨t, x, v⟩ := s
  simp only at hs1 hs2 ⊢
  have hQ := Qreal_lift hFm hF0 t x v
  have hT : ψ.transportDerivative t (Torus.piX x, v) = ReaderBzC.Dt φ t x v := hψ2 t hs1 x hs2 v
  have hP : ψ.toFun t (Torus.piX x) v = φ t x v := hψ1 t (by linarith) x v
  have hG : ReaderBzC.Gof (fun p => Ft t (Torus.liftP p)) (x, v) =
      relativeDensity Ft t (Torus.piX x, v) := by
    simp only [ReaderBzC.Gof, relativeDensity, Pieces.Mx_eq]
    rfl
  have hd := hb (relativeDensity Ft t (Torus.piX x, v))
    (div_nonneg (hF0 _ _) (Pieces.maxwellian_pos _).le)
  rw [hQ, hG, ← hT, ← hP, ← hd, Pieces.Mx_eq]
  rfl

theorem reader_ae_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ) (ψ : KineticTest)
    (hψ1 : ∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v,
      ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v)
    (hψ2 : ∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
      ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v)
    (b : Renormalization)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z) :
    (fun s : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) =>
      ReaderBzC.Mx s.2.2 * b.toFun (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
          Ft t (Torus.liftP p)) s.1) s.2) * ReaderBzC.Dt φ s.1 s.2.1 s.2.2 +
        deriv b.toFun (ReaderBzC.Gof ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
          Ft t (Torus.liftP p)) s.1) s.2) *
          ReaderBzC.Qreal ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
            Ft t (Torus.liftP p)) s.1) s.2 * φ s.1 s.2.1 s.2.2)
      =ᵐ[((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ]
      fun s => renormalizedIntegrand Ft b ψ (s.1, Torus.liftP s.2) := by
  have h1 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have h2 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.2.1 ∈ ReaderBzC.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae Torus.ae_mem_cube)
  filter_upwards [h1, h2] with s hs1 hs2
  exact reader_integrand_eq hFm hF0 φ ψ hψ1 hψ2 b hb s hs1 hs2

/-! ### The target -/

theorem renorm_clause {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → β 0 = 0 →
      (∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv β z| ≤ C / (1 + z)) →
      ∀ φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ, ReaderBzC.IsTest φ →
        (∫ s, (ReaderBzC.Mx s.2.2 * β (ReaderBzC.Gof
              ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p))
                s.1) s.2) * ReaderBzC.Dt φ s.1 s.2.1 s.2.2 +
                deriv β (ReaderBzC.Gof
                  ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
                    Ft t (ClosureBz.Torus.liftP p)) s.1) s.2) *
                  ReaderBzC.Qreal ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
                    Ft t (ClosureBz.Torus.liftP p)) s.1) s.2 * φ s.1 s.2.1 s.2.2)
            ∂((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) +
          (∫ p, ReaderBzC.Mx p.2 * β ((fun p => g₀ (ClosureBz.Torus.liftP p)) p /
              ReaderBzC.Mx p.2) * φ 0 p.1 p.2 ∂(ReaderBzC.μΩ)) = 0 := by
  intro β hβ h0 hC φ hφ
  obtain ⟨b, rfl, hb⟩ := Test.renorm_of β hβ h0 hC
  obtain ⟨ψ, hψ1, hψ2⟩ := Test.test_of φ hφ
  have hfr := hA.renormalized_equation b ψ
  have hST : (∫ s, (ReaderBzC.Mx s.2.2 * b.toFun (ReaderBzC.Gof
              ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p))
                s.1) s.2) * ReaderBzC.Dt φ s.1 s.2.1 s.2.2 +
                deriv b.toFun (ReaderBzC.Gof
                  ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
                    Ft t (ClosureBz.Torus.liftP p)) s.1) s.2) *
                  ReaderBzC.Qreal ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
                    Ft t (ClosureBz.Torus.liftP p)) s.1) s.2 * φ s.1 s.2.1 s.2.2)
            ∂((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) =
      ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p := by
    calc _ = ∫ s, renormalizedIntegrand Ft b ψ (s.1, Torus.liftP s.2)
            ∂((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
          integral_congr_ae (reader_ae_eq hFm hF0 φ ψ hψ1 hψ2 b hb)
      _ = ∫ p, renormalizedIntegrand Ft b ψ p
            ∂(Measure.map (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, Torus.liftP q.2))
              ((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) :=
          (integral_map Torus.measurePreserving_liftST.measurable.aemeasurable
            (measurable_renorm_Ft hFm hF0 b hβ hb ψ).aestronglyMeasurable).symm
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand Ft b ψ p := by
          rw [Torus.measurePreserving_liftST.map_eq]
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p :=
          integral_congr_ae (renorm_ae_eq hA hFm hF0 hFe b hβ hb ψ).symm
  have hI : (∫ p, ReaderBzC.Mx p.2 * b.toFun ((fun p => g₀ (ClosureBz.Torus.liftP p)) p /
              ReaderBzC.Mx p.2) * φ 0 p.1 p.2 ∂(ReaderBzC.μΩ)) =
      ∫ z, maxwellian z.2 * b.toFun (f₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 := by
    calc _ = ∫ p, (fun z : Phase => maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) *
              ψ.toFun 0 z.1 z.2) (Torus.liftP p) ∂(ReaderBzC.μΩ) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          have hP : ψ.toFun 0 (Torus.piX p.1) p.2 = φ 0 p.1 p.2 := hψ1 0 (by norm_num) p.1 p.2
          simp only [Pieces.Mx_eq, Torus.liftP, hP]
      _ = ∫ z, maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 :=
          Torus.integral_liftP (fun z : Phase => maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) *
            ψ.toFun 0 z.1 z.2)
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hgf] with z hz
          rw [hz]
  rw [hST, hI]
  exact hfr

end ClosureBz.Renorm

#print axioms ClosureBz.Renorm.ae_eq_of_ae_slices
#print axioms ClosureBz.Renorm.measurable_renorm_Ft
#print axioms ClosureBz.Renorm.renorm_ae_eq
#print axioms ClosureBz.Renorm.Qreal_lift
#print axioms ClosureBz.Renorm.reader_integrand_eq
#print axioms ClosureBz.Renorm.reader_ae_eq
#print axioms ClosureBz.Renorm.renorm_clause
