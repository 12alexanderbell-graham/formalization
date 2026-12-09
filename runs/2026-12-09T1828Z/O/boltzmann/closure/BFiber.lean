import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BSphere

/-!
# Closure lemma S5: gain and loss fibers (run 2026-12-09T1828Z, wave 1, W4)

For a nonnegative density `f` and its lift `fl (x, v) = f (πx, v)` to reader C's phase space
(`πx = fun i => (x i : AddCircle 1)`):
* `gainQ_eq`  : reader C's `gainQ fl (x, v)` is the lintegral of `ofReal` of the frozen gain fiber;
* `lossQ_eq`  : reader C's `lossQ fl (x, v)` is the lintegral of `ofReal` of the frozen loss fiber
  (Tonelli and the sphere average `∫_{S²} |⟪u, ω⟫| dσ = 2π‖u‖`; needs `f` measurable);
* `ofReal_gain`, `ofReal_loss` : for an integrable fiber the frozen (Bochner) gain / loss is the
  `toReal` of that lintegral;
* `Qreal_eq`  : so reader C's real collision operator equals the frozen one where both fibers are
  integrable.
-/

open MeasureTheory Set OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

namespace ClosureBz.Fiber

noncomputable section

instance sphereArea_isFiniteMeasure : IsFiniteMeasure sphereArea := by
  unfold sphereArea; infer_instance

instance sphereArea_sigmaFinite : SigmaFinite sphereArea := inferInstance
instance sphereArea_sFinite : SFinite sphereArea := inferInstance
instance velSphere_sigmaFinite : SigmaFinite ((volume : Measure Velocity).prod sphereArea) :=
  Measure.prod.instSigmaFinite
instance velSphere_sFinite : SFinite ((volume : Measure Velocity).prod sphereArea) :=
  inferInstance

theorem gainQ_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (x : ReaderBzC.Xs) (v : Velocity) :
    ReaderBzC.gainQ (fun p => f ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)) (x, v) =
      ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        f ((fun i => (x i : AddCircle (1 : ℝ))), scatterLeft v q.1 q.2) *
        f ((fun i => (x i : AddCircle (1 : ℝ))), scatterRight v q.1 q.2))
        ∂((volume : Measure Velocity).prod sphereArea) := by
  unfold ReaderBzC.gainQ
  refine lintegral_congr fun q => ?_
  have hk : 0 ≤ collisionKernel v q.1 q.2 := abs_nonneg _
  rw [ENNReal.ofReal_mul (mul_nonneg hk (hf _)), ENNReal.ofReal_mul hk]
  rfl

theorem ofReal_gain (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity)
    (hi : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
        f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2))
      ((volume : Measure Velocity).prod sphereArea)) :
    ENNReal.ofReal (gain f xb v) = ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2))
        ∂((volume : Measure Velocity).prod sphereArea) := by
  unfold gain
  refine ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q => ?_)
  have := hf (xb, scatterLeft v q.1 q.2)
  have := hf (xb, scatterRight v q.1 q.2)
  have : 0 ≤ collisionKernel v q.1 q.2 := abs_nonneg _
  simp only [Pi.zero_apply]
  positivity

theorem ofReal_loss (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity)
    (hi : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
      ((volume : Measure Velocity).prod sphereArea)) :
    ENNReal.ofReal (loss f xb v) = ∫⁻ q : Velocity × Sphere,
      ENNReal.ofReal (collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
        ∂((volume : Measure Velocity).prod sphereArea) := by
  unfold loss
  refine ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q => ?_)
  have := hf (xb, v)
  have := hf (xb, q.1)
  have : 0 ≤ collisionKernel v q.1 q.2 := abs_nonneg _
  simp only [Pi.zero_apply]
  positivity

theorem lossQ_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (x : ReaderBzC.Xs)
    (v : Velocity) :
    ReaderBzC.lossQ (fun p => f ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)) (x, v) =
      ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        f ((fun i => (x i : AddCircle (1 : ℝ))), v) * f ((fun i => (x i : AddCircle (1 : ℝ))), q.1))
        ∂((volume : Measure Velocity).prod sphereArea) := by
  set xb : Position := fun i => (x i : AddCircle (1 : ℝ)) with hxb
  have h1 : Measurable fun q : Velocity × Sphere => f (xb, q.1) :=
    hm.comp (measurable_const.prodMk measurable_fst)
  have h2 : Measurable fun q : Velocity × Sphere => collisionKernel v q.1 q.2 := by
    unfold collisionKernel normalComponent
    exact (by fun_prop : Continuous fun q : Velocity × Sphere => |inner ℝ (v - q.1) (q.2 : Velocity)|).measurable
  have hmeas : Measurable fun q : Velocity × Sphere =>
      ENNReal.ofReal (collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1)) :=
    ENNReal.measurable_ofReal.comp ((h2.mul measurable_const).mul h1)
  symm
  calc ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
        ∂((volume : Measure Velocity).prod sphereArea)
      = ∫⁻ w : Velocity, ENNReal.ofReal (f (xb, v)) * (ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (f (xb, w)))) := by
        rw [lintegral_prod _ hmeas.aemeasurable]
        refine lintegral_congr fun w => ?_
        have hpt : ∀ ω : Sphere,
            ENNReal.ofReal (collisionKernel v w ω * f (xb, v) * f (xb, w)) =
              ENNReal.ofReal |inner ℝ (v - w) (ω : Velocity)| *
                (ENNReal.ofReal (f (xb, v)) * ENNReal.ofReal (f (xb, w))) := by
          intro ω
          have hk : 0 ≤ collisionKernel v w ω := abs_nonneg _
          rw [mul_assoc, ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (hf _)]
          rfl
        refine (lintegral_congr fun ω => hpt ω).trans ?_
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        rw [sphereArea, ClosureBz.lintegral_abs_inner_sphere (v - w),
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ReaderBzC.lossQ (fun p => f ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)) (x, v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

theorem gain_nonneg (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity) :
    0 ≤ gain f xb v := by
  unfold gain
  refine integral_nonneg fun q => ?_
  have := hf (xb, scatterLeft v q.1 q.2)
  have := hf (xb, scatterRight v q.1 q.2)
  have : 0 ≤ collisionKernel v q.1 q.2 := abs_nonneg _
  positivity

theorem loss_nonneg (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity) :
    0 ≤ loss f xb v := by
  unfold loss
  refine integral_nonneg fun q => ?_
  have := hf (xb, v)
  have := hf (xb, q.1)
  have : 0 ≤ collisionKernel v q.1 q.2 := abs_nonneg _
  positivity

theorem Qreal_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (x : ReaderBzC.Xs)
    (v : Velocity)
    (hg : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
        f ((fun i => (x i : AddCircle (1 : ℝ))), scatterLeft v q.1 q.2) *
        f ((fun i => (x i : AddCircle (1 : ℝ))), scatterRight v q.1 q.2))
      ((volume : Measure Velocity).prod sphereArea))
    (hl : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
        f ((fun i => (x i : AddCircle (1 : ℝ))), v) * f ((fun i => (x i : AddCircle (1 : ℝ))), q.1))
      ((volume : Measure Velocity).prod sphereArea)) :
    ReaderBzC.Qreal (fun p => f ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)) (x, v) =
      collision f (fun i => (x i : AddCircle (1 : ℝ))) v := by
  unfold ReaderBzC.Qreal collision
  rw [gainQ_eq f hf, lossQ_eq f hf hm, ← ofReal_gain f hf _ v hg, ← ofReal_loss f hf _ v hl,
    ENNReal.toReal_ofReal (gain_nonneg f hf _ v), ENNReal.toReal_ofReal (loss_nonneg f hf _ v)]

end

end ClosureBz.Fiber

#print axioms ClosureBz.Fiber.gainQ_eq
#print axioms ClosureBz.Fiber.ofReal_gain
#print axioms ClosureBz.Fiber.ofReal_loss
#print axioms ClosureBz.Fiber.lossQ_eq
#print axioms ClosureBz.Fiber.Qreal_eq
