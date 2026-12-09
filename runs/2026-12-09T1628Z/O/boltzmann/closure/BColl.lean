import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness

/-!
# Closure lemma S3: the collision change of variables

For a fixed unit vector `ω`, `(v, w) ↦ (v', w')` is a linear involution of `ℝ³ × ℝ³`, hence preserves
Lebesgue measure (C1). On `ℝ³ × (ℝ³ × S²)` the joint collision map preserves
`volume × (volume × sphereArea)`, so `gain`, `loss` and `entropyDissipation` are insensitive to
changing a density on a null set of phase space (C2), and the collision fibers of an
a.e.-strongly-measurable density are a.e.-strongly measurable, as are `gain` and `loss` (C3).
-/

namespace ClosureBz

open OAI.BoltzmannNonuniqueness
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

instance sphereArea_isFiniteMeasure : IsFiniteMeasure sphereArea := by
  unfold sphereArea; infer_instance

-- Explicit instances: the instance search for `SFinite (volume.prod sphereArea)` otherwise fails
-- (it explores the Haar/locally-finite branches first and gives up).
instance sphereArea_sigmaFinite : SigmaFinite sphereArea := inferInstance
instance sphereArea_sFinite : SFinite sphereArea := inferInstance
instance velSphere_sigmaFinite : SigmaFinite ((volume : Measure Velocity).prod sphereArea) :=
  Measure.prod.instSigmaFinite
instance velSphere_sFinite : SFinite ((volume : Measure Velocity).prod sphereArea) :=
  inferInstance

/-! ## C1. The collision map for a fixed direction -/

/-- The collision map `(v, w) ↦ (v', w')` for a fixed unit vector `ω`. -/
def collMap (ω : Sphere) (p : Velocity × Velocity) : Velocity × Velocity :=
  (scatterLeft p.1 p.2 ω, scatterRight p.1 p.2 ω)

lemma inner_sphere_self (ω : Sphere) : ⟪(ω : Velocity), (ω : Velocity)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω]; norm_num

lemma normalComponent_scatter (v w : Velocity) (ω : Sphere) :
    normalComponent (scatterLeft v w ω) (scatterRight v w ω) ω = -normalComponent v w ω := by
  set a := normalComponent v w ω with ha
  have h : scatterLeft v w ω - scatterRight v w ω = (v - w) - (2 * a) • (ω : Velocity) := by
    simp only [scatterLeft, scatterRight, ← ha]
    rw [two_mul, add_smul]; abel
  rw [normalComponent, h, inner_sub_left, real_inner_smul_left, inner_sphere_self]
  rw [ha, normalComponent]; ring

lemma collisionKernel_scatter (v w : Velocity) (ω : Sphere) :
    collisionKernel (scatterLeft v w ω) (scatterRight v w ω) ω = collisionKernel v w ω := by
  simp only [collisionKernel, normalComponent_scatter, abs_neg]

lemma scatterLeft_scatter (v w : Velocity) (ω : Sphere) :
    scatterLeft (scatterLeft v w ω) (scatterRight v w ω) ω = v := by
  have h := normalComponent_scatter v w ω
  rw [scatterLeft, h, neg_smul, sub_neg_eq_add, scatterLeft, sub_add_cancel]

lemma scatterRight_scatter (v w : Velocity) (ω : Sphere) :
    scatterRight (scatterLeft v w ω) (scatterRight v w ω) ω = w := by
  have h := normalComponent_scatter v w ω
  rw [scatterRight, h, neg_smul, scatterRight, add_neg_cancel_right]

/-- C1: the collision map is an involution. -/
theorem collMap_collMap (ω : Sphere) (p : Velocity × Velocity) :
    collMap ω (collMap ω p) = p := by
  obtain ⟨v, w⟩ := p
  simp only [collMap, scatterLeft_scatter, scatterRight_scatter]

/-- The collision map as a linear map. -/
def collLin (ω : Sphere) : (Velocity × Velocity) →ₗ[ℝ] (Velocity × Velocity) where
  toFun := collMap ω
  map_add' p q := by
    have e : (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) := by abel
    simp only [collMap, scatterLeft, scatterRight, normalComponent, Prod.fst_add, Prod.snd_add,
      e, inner_add_left, add_smul, Prod.mk_add_mk]
    ext <;> simp only <;> abel_nf
  map_smul' c p := by
    simp only [collMap, scatterLeft, scatterRight, normalComponent, Prod.smul_fst, Prod.smul_snd,
      ← smul_sub, real_inner_smul_left, mul_smul, RingHom.id_apply, Prod.smul_mk, smul_add]

lemma collLin_apply (ω : Sphere) (p : Velocity × Velocity) : collLin ω p = collMap ω p := rfl

lemma abs_det_collLin (ω : Sphere) : |LinearMap.det (collLin ω)| = 1 := by
  have hinv : (collLin ω).comp (collLin ω) = LinearMap.id :=
    LinearMap.ext fun p => collMap_collMap ω p
  have hdet : LinearMap.det (collLin ω) * LinearMap.det (collLin ω) = 1 := by
    rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
  have h2 : |LinearMap.det (collLin ω)| * |LinearMap.det (collLin ω)| = 1 := by
    rw [abs_mul_abs_self, hdet]
  rcases mul_self_eq_one_iff.mp h2 with h | h
  · exact h
  · have := abs_nonneg (LinearMap.det (collLin ω)); linarith

lemma continuous_collMap (ω : Sphere) : Continuous (collMap ω) :=
  (collLin ω).continuous_of_finiteDimensional

/-- C1: the collision map preserves Lebesgue measure on `ℝ³ × ℝ³`. -/
theorem collMap_measurePreserving (ω : Sphere) :
    MeasurePreserving (collMap ω) ((volume : Measure Velocity).prod volume)
      ((volume : Measure Velocity).prod volume) := by
  have hne : LinearMap.det (collLin ω) ≠ 0 := by
    intro h; have := abs_det_collLin ω; rw [h, abs_zero] at this; exact zero_ne_one this
  have : Measure.IsAddHaarMeasure (volume : Measure (Velocity × Velocity)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨(continuous_collMap ω).measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Velocity × Velocity)) hne
  rw [abs_inv, abs_det_collLin, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

/-! ## C2. The collision map on the joint space -/


/-- The joint collision map `(v, (w, ω)) ↦ (v', (w', ω))`. -/
def jointColl (p : Velocity × (Velocity × Sphere)) : Velocity × (Velocity × Sphere) :=
  (scatterLeft p.1 p.2.1 p.2.2, (scatterRight p.1 p.2.1 p.2.2, p.2.2))

/-- The measure on the joint space `ℝ³ × (ℝ³ × S²)`. -/
abbrev jointMeasure : Measure (Velocity × (Velocity × Sphere)) :=
  (volume : Measure Velocity).prod ((volume : Measure Velocity).prod sphereArea)

/-- The full measure of `entropyDissipation` on `𝕋³ × (ℝ³ × (ℝ³ × S²))`. -/
abbrev bigMeasure : Measure (Position × (Velocity × (Velocity × Sphere))) :=
  (volume : Measure Position).prod jointMeasure

lemma measurable_collMap_uncurry :
    Measurable (Function.uncurry fun (ω : Sphere) (p : Velocity × Velocity) => collMap ω p) := by
  apply Continuous.measurable
  unfold collMap scatterLeft scatterRight normalComponent
  fun_prop

/-- Reordering `(v, (w, ω)) ↦ (ω, (v, w))` is measure preserving. -/
lemma reorder_measurePreserving :
    MeasurePreserving (fun p : Velocity × (Velocity × Sphere) => (p.2.2, (p.1, p.2.1)))
      jointMeasure (sphereArea.prod ((volume : Measure Velocity).prod volume)) := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure Velocity) (volume : Measure Velocity)
    sphereArea).symm
  have h2 := Measure.measurePreserving_swap (μ := (volume : Measure Velocity).prod
    (volume : Measure Velocity)) (ν := sphereArea)
  exact h2.comp h1

/-- Inverse reordering `(ω, (v, w)) ↦ (v, (w, ω))` is measure preserving. -/
lemma reorder'_measurePreserving :
    MeasurePreserving (fun p : Sphere × (Velocity × Velocity) => (p.2.1, (p.2.2, p.1)))
      (sphereArea.prod ((volume : Measure Velocity).prod volume)) jointMeasure := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure Velocity) (volume : Measure Velocity)
    sphereArea)
  have h2 := Measure.measurePreserving_swap (μ := sphereArea) (ν := (volume : Measure Velocity).prod
    (volume : Measure Velocity))
  exact h1.comp h2

/-- C2: the joint collision map preserves `volume × (volume × sphereArea)`. -/
theorem jointColl_measurePreserving : MeasurePreserving jointColl jointMeasure jointMeasure := by
  have hsk : MeasurePreserving (fun q : Sphere × (Velocity × Velocity) => (id q.1, collMap q.1 q.2))
      (sphereArea.prod ((volume : Measure Velocity).prod volume))
      (sphereArea.prod ((volume : Measure Velocity).prod volume)) :=
    (MeasurePreserving.id sphereArea).skew_product measurable_collMap_uncurry
      (ae_of_all _ fun ω => (collMap_measurePreserving ω).map_eq)
  exact (reorder'_measurePreserving.comp hsk).comp reorder_measurePreserving

/-- Swapping the two velocities `(v, (w, ω)) ↦ (w, (v, ω))` is measure preserving. -/
lemma swapVW_measurePreserving :
    MeasurePreserving (fun p : Velocity × (Velocity × Sphere) => (p.2.1, (p.1, p.2.2)))
      jointMeasure jointMeasure := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure Velocity) (volume : Measure Velocity)
    sphereArea)
  have h2 : MeasurePreserving (Prod.map Prod.swap id)
      (((volume : Measure Velocity).prod (volume : Measure Velocity)).prod sphereArea)
      (((volume : Measure Velocity).prod (volume : Measure Velocity)).prod sphereArea) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id sphereArea)
  exact (h1.comp h2).comp h1.symm

/-- `(x, (v, q)) ↦ (x, v)` is quasi-measure-preserving into phase space. -/
lemma proj_qmp : Measure.QuasiMeasurePreserving
    (fun b : Position × (Velocity × (Velocity × Sphere)) => ((b.1, b.2.1) : Phase))
    bigMeasure (volume : Measure Phase) := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure Position) (volume : Measure Velocity)
    ((volume : Measure Velocity).prod sphereArea)).symm
  exact (Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving

/-- The four phase-space evaluation points `(x,v)`, `(x,w)`, `(x,v')`, `(x,w')` of the
collision integrands are quasi-measure-preserving into phase space. -/
lemma projW_qmp : Measure.QuasiMeasurePreserving
    (fun b : Position × (Velocity × (Velocity × Sphere)) => ((b.1, b.2.2.1) : Phase))
    bigMeasure (volume : Measure Phase) :=
  proj_qmp.comp ((MeasurePreserving.id (volume : Measure Position)).prod
    swapVW_measurePreserving).quasiMeasurePreserving

lemma projL_qmp : Measure.QuasiMeasurePreserving
    (fun b : Position × (Velocity × (Velocity × Sphere)) =>
      ((b.1, scatterLeft b.2.1 b.2.2.1 b.2.2.2) : Phase))
    bigMeasure (volume : Measure Phase) :=
  proj_qmp.comp ((MeasurePreserving.id (volume : Measure Position)).prod
    jointColl_measurePreserving).quasiMeasurePreserving

lemma projR_qmp : Measure.QuasiMeasurePreserving
    (fun b : Position × (Velocity × (Velocity × Sphere)) =>
      ((b.1, scatterRight b.2.1 b.2.2.1 b.2.2.2) : Phase))
    bigMeasure (volume : Measure Phase) :=
  projW_qmp.comp ((MeasurePreserving.id (volume : Measure Position)).prod
    jointColl_measurePreserving).quasiMeasurePreserving

/-- If `f = g` a.e. on phase space, then at a.e. point of `𝕋³ × ℝ³ × ℝ³ × S²` they agree at
all four collision arguments. -/
theorem ae_eq_collision_args {f g : Density} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ b ∂bigMeasure,
      f (b.1, b.2.1) = g (b.1, b.2.1) ∧ f (b.1, b.2.2.1) = g (b.1, b.2.2.1) ∧
      f (b.1, scatterLeft b.2.1 b.2.2.1 b.2.2.2) = g (b.1, scatterLeft b.2.1 b.2.2.1 b.2.2.2) ∧
      f (b.1, scatterRight b.2.1 b.2.2.1 b.2.2.2) =
        g (b.1, scatterRight b.2.1 b.2.2.1 b.2.2.2) := by
  filter_upwards [proj_qmp.ae hfg, projW_qmp.ae hfg, projL_qmp.ae hfg, projR_qmp.ae hfg]
    with b h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Transfer of an a.e. statement on `𝕋³ × (ℝ³ × (ℝ³ × S²))` to an a.e.-in-`(x, v)`,
a.e.-in-`(w, ω)` statement. -/
lemma ae_ae_of_ae_big {P : Position × (Velocity × (Velocity × Sphere)) → Prop}
    (h : ∀ᵐ b ∂bigMeasure, P b) :
    ∀ᵐ z ∂(volume : Measure Phase), ∀ᵐ q ∂((volume : Measure Velocity).prod sphereArea),
      P (z.1, (z.2, q)) := by
  have hA := (measurePreserving_prodAssoc (volume : Measure Position) (volume : Measure Velocity)
    ((volume : Measure Velocity).prod sphereArea)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hA

/-- C2, fiber form: if `f = g` a.e., then for a.e. `(x, v)` the `gain` fibers agree a.e. -/
theorem gain_fiber_ae_eq {f g : Density} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ z ∂(volume : Measure Phase),
      (fun q : Velocity × Sphere => collisionKernel z.2 q.1 q.2 * f (z.1, scatterLeft z.2 q.1 q.2) *
        f (z.1, scatterRight z.2 q.1 q.2)) =ᵐ[(volume : Measure Velocity).prod sphereArea]
      (fun q : Velocity × Sphere => collisionKernel z.2 q.1 q.2 * g (z.1, scatterLeft z.2 q.1 q.2) *
        g (z.1, scatterRight z.2 q.1 q.2)) := by
  filter_upwards [ae_ae_of_ae_big (ae_eq_collision_args hfg)] with z hz
  filter_upwards [hz] with q hq
  simp only [hq.2.2.1, hq.2.2.2]

/-- C2, fiber form: if `f = g` a.e., then for a.e. `(x, v)` the `loss` fibers agree a.e. -/
theorem loss_fiber_ae_eq {f g : Density} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ z ∂(volume : Measure Phase),
      (fun q : Velocity × Sphere => collisionKernel z.2 q.1 q.2 * f z * f (z.1, q.1))
        =ᵐ[(volume : Measure Velocity).prod sphereArea]
      (fun q : Velocity × Sphere => collisionKernel z.2 q.1 q.2 * g z * g (z.1, q.1)) := by
  filter_upwards [ae_ae_of_ae_big (ae_eq_collision_args hfg)] with z hz
  filter_upwards [hz] with q hq
  simp only [hq.1, hq.2.1]

/-- C2: `gain` is a.e.-insensitive. -/
theorem gain_ae_eq {f g : Density} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ z ∂(volume : Measure Phase), gain f z.1 z.2 = gain g z.1 z.2 := by
  filter_upwards [ae_ae_of_ae_big (ae_eq_collision_args hfg)] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with q hq
  simp only [hq.2.2.1, hq.2.2.2]

/-- C2: `loss` is a.e.-insensitive. -/
theorem loss_ae_eq {f g : Density} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ z ∂(volume : Measure Phase), loss f z.1 z.2 = loss g z.1 z.2 := by
  filter_upwards [ae_ae_of_ae_big (ae_eq_collision_args hfg)] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with q hq
  simp only [hq.1, hq.2.1]

/-- C2: `entropyDissipation` is a.e.-insensitive. -/
theorem entropyDissipation_congr_ae {f g : Density} (hfg : f =ᵐ[volume] g) :
    entropyDissipation f = entropyDissipation g := by
  unfold entropyDissipation
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_eq_collision_args hfg] with b hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

/-! ## C3. Measurability of the collision fibers -/

/-- The fiber measure `volume × sphereArea` on `ℝ³ × S²`. -/
abbrev fiberMeasure : Measure (Velocity × Sphere) := (volume : Measure Velocity).prod sphereArea

/-- `((x, v), q) ↦ (x, (v, q))` sends `(volume on Phase) × fiberMeasure` to `bigMeasure`. -/
lemma assoc_measurePreserving :
    MeasurePreserving (fun c : Phase × (Velocity × Sphere) => (c.1.1, (c.1.2, c.2)))
      ((volume : Measure Phase).prod fiberMeasure) bigMeasure :=
  measurePreserving_prodAssoc (volume : Measure Position) (volume : Measure Velocity)
    fiberMeasure

lemma continuous_collisionKernel_fiber :
    Continuous (fun c : Phase × (Velocity × Sphere) => collisionKernel c.1.2 c.2.1 c.2.2) := by
  unfold collisionKernel normalComponent; fun_prop

/-- The integrand of `gain`, as a function on `Phase × (ℝ³ × S²)`. -/
def gainIntegrand (F : Density) (c : Phase × (Velocity × Sphere)) : ℝ :=
  collisionKernel c.1.2 c.2.1 c.2.2 * F (c.1.1, scatterLeft c.1.2 c.2.1 c.2.2) *
    F (c.1.1, scatterRight c.1.2 c.2.1 c.2.2)

/-- The integrand of `loss`, as a function on `Phase × (ℝ³ × S²)`. -/
def lossIntegrand (F : Density) (c : Phase × (Velocity × Sphere)) : ℝ :=
  collisionKernel c.1.2 c.2.1 c.2.2 * F c.1 * F (c.1.1, c.2.1)

lemma gain_eq_integral (F : Density) (z : Phase) :
    gain F z.1 z.2 = ∫ q, gainIntegrand F (z, q) ∂fiberMeasure := rfl

lemma loss_eq_integral (F : Density) (z : Phase) :
    loss F z.1 z.2 = ∫ q, lossIntegrand F (z, q) ∂fiberMeasure := rfl

/-- C3: the `gain` integrand is a.e.-strongly measurable on the joint space. -/
theorem gainIntegrand_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    AEStronglyMeasurable (gainIntegrand F) ((volume : Measure Phase).prod fiberMeasure) := by
  have hL := hF.comp_quasiMeasurePreserving
    (projL_qmp.comp assoc_measurePreserving.quasiMeasurePreserving)
  have hR := hF.comp_quasiMeasurePreserving
    (projR_qmp.comp assoc_measurePreserving.quasiMeasurePreserving)
  exact (continuous_collisionKernel_fiber.aestronglyMeasurable.mul hL).mul hR

/-- C3: the `loss` integrand is a.e.-strongly measurable on the joint space. -/
theorem lossIntegrand_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    AEStronglyMeasurable (lossIntegrand F) ((volume : Measure Phase).prod fiberMeasure) := by
  have h1 := hF.comp_quasiMeasurePreserving
    (proj_qmp.comp assoc_measurePreserving.quasiMeasurePreserving)
  have h2 := hF.comp_quasiMeasurePreserving
    (projW_qmp.comp assoc_measurePreserving.quasiMeasurePreserving)
  exact (continuous_collisionKernel_fiber.aestronglyMeasurable.mul h1).mul h2

/-- C3: for a.e. `(x, v)` the `gain` fiber integrand is a.e.-strongly measurable. -/
theorem gain_fiber_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    ∀ᵐ z ∂(volume : Measure Phase), AEStronglyMeasurable (fun q : Velocity × Sphere =>
      collisionKernel z.2 q.1 q.2 * F (z.1, scatterLeft z.2 q.1 q.2) *
        F (z.1, scatterRight z.2 q.1 q.2)) fiberMeasure :=
  (gainIntegrand_aestronglyMeasurable hF).prodMk_left

/-- C3: for a.e. `(x, v)` the `loss` fiber integrand is a.e.-strongly measurable. -/
theorem loss_fiber_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    ∀ᵐ z ∂(volume : Measure Phase), AEStronglyMeasurable (fun q : Velocity × Sphere =>
      collisionKernel z.2 q.1 q.2 * F z * F (z.1, q.1)) fiberMeasure :=
  (lossIntegrand_aestronglyMeasurable hF).prodMk_left

/-- C3: `(x, v) ↦ gain F x v` is a.e.-strongly measurable. -/
theorem gain_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    AEStronglyMeasurable (fun z : Phase => gain F z.1 z.2) (volume : Measure Phase) :=
  (gainIntegrand_aestronglyMeasurable hF).integral_prod_right'

/-- C3: `(x, v) ↦ loss F x v` is a.e.-strongly measurable. -/
theorem loss_aestronglyMeasurable {F : Density}
    (hF : AEStronglyMeasurable F (volume : Measure Phase)) :
    AEStronglyMeasurable (fun z : Phase => loss F z.1 z.2) (volume : Measure Phase) :=
  (lossIntegrand_aestronglyMeasurable hF).integral_prod_right'

end

end ClosureBz

#print axioms ClosureBz.collMap_collMap
#print axioms ClosureBz.collMap_measurePreserving
#print axioms ClosureBz.collisionKernel_scatter
#print axioms ClosureBz.jointColl_measurePreserving
#print axioms ClosureBz.ae_eq_collision_args
#print axioms ClosureBz.gain_fiber_ae_eq
#print axioms ClosureBz.loss_fiber_ae_eq
#print axioms ClosureBz.gain_ae_eq
#print axioms ClosureBz.loss_ae_eq
#print axioms ClosureBz.entropyDissipation_congr_ae
#print axioms ClosureBz.gain_fiber_aestronglyMeasurable
#print axioms ClosureBz.loss_fiber_aestronglyMeasurable
#print axioms ClosureBz.gain_aestronglyMeasurable
#print axioms ClosureBz.loss_aestronglyMeasurable
