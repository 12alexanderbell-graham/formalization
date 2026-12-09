import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.ATorus
import Closure.BPieces
import Closure.BColl
import Closure.BSphere
import Closure.BFiber
import Closure.BCollA

/-!
# W11 `ACollA` (run 2026-12-09T1828Z, wave 3): reader A's collision clauses

For a frozen solution `AdmissibleGlobal f₀ F` and a good representative `Ft` (jointly measurable,
pointwise nonnegative, `Ft t = F t` a.e. for `t ≥ 0`), reader A's solution
`FA t x v = Ft t (torusProjection x, v)` satisfies
* `clauseII_collision` : the first conjunct of `ReaderBzA.ClauseII F0A FA` (for every `T`, also
  negative: AE-measurability and finite `∫⁻` of `Qplus/ofReal (1+G)` and `Qminus/ofReal (1+G)` on
  `μST (Icc 0 T)`);
* `gainLossIntegrable` : `ReaderBzA.GainLossIntegrable FA T` from the frozen `StrongEarly T F`.

Reusable helpers:
* `M_eq` : reader A's Maxwellian is the frozen `maxwellian`;
* `Qplus_eq`, `Qminus_eq`, `G_eq` : reader A's objects at `(t, x, v)` are `CollA.gainK Ft`,
  `CollA.lossK Ft`, `relativeDensity Ft` at `(t, liftA (x, v))`;
* `reader_finite` : a measurable `K` on frozen space-time with finite `∫⁻` on `boundedTimes T`
  (for `T ≥ 0`) gives the two reader-A conjuncts (AE-measurable, finite `∫⁻`) for
  `q ↦ K (q.1, liftA q.2)` on `μST (Icc 0 T)`, for every `T`.
-/

noncomputable section

namespace ClosureBz.ACollA

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

/-! ### Reader A's objects in terms of `Ft` -/

theorem M_eq (v : ReaderBzA.E) : ReaderBzA.M v = maxwellian v := by
  unfold ReaderBzA.M maxwellian
  rw [Real.rpow_neg (by positivity)]

theorem G_eq (Ft : Evolution) (t : ℝ) (x v : ReaderBzA.E) :
    ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) t x) v =
      relativeDensity Ft t (ClosureBz.ATorus.liftA (x, v)) := by
  unfold ReaderBzA.G relativeDensity
  rw [M_eq]
  rfl

theorem Qplus_eq (Ft : Evolution) (t : ℝ) (x v : ReaderBzA.E) :
    ReaderBzA.Qplus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) t x) v =
      ClosureBz.CollA.gainK Ft (t, ClosureBz.ATorus.liftA (x, v)) :=
  rfl

theorem Qminus_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (x v : ReaderBzA.E) :
    ReaderBzA.Qminus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) t x) v =
      ClosureBz.CollA.lossK Ft (t, ClosureBz.ATorus.liftA (x, v)) := by
  set xb : Position := torusProjection x with hxb
  have h1 : Measurable fun q : Velocity × Sphere => Ft t (xb, q.1) :=
    hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))
  have h2 : Measurable fun q : Velocity × Sphere => collisionKernel v q.1 q.2 := by
    unfold collisionKernel normalComponent
    exact (by fun_prop : Continuous fun q : Velocity × Sphere =>
      |inner ℝ (v - q.1) (q.2 : Velocity)|).measurable
  have hmeas : Measurable fun q : Velocity × Sphere =>
      ENNReal.ofReal (collisionKernel v q.1 q.2 * Ft t (xb, v) * Ft t (xb, q.1)) :=
    ENNReal.measurable_ofReal.comp ((h2.mul measurable_const).mul h1)
  show ENNReal.ofReal (Ft t (xb, v)) * (ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ w, ENNReal.ofReal (‖v - w‖ * Ft t (xb, w))) =
    ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
      Ft t (xb, v) * Ft t (xb, q.1)) ∂((volume : Measure Velocity).prod sphereArea)
  symm
  calc ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        Ft t (xb, v) * Ft t (xb, q.1)) ∂((volume : Measure Velocity).prod sphereArea)
      = ∫⁻ w : Velocity, ENNReal.ofReal (Ft t (xb, v)) * (ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (‖v - w‖ * Ft t (xb, w))) := by
        rw [lintegral_prod _ hmeas.aemeasurable]
        refine lintegral_congr fun w => ?_
        have hpt : ∀ ω : Sphere,
            ENNReal.ofReal (collisionKernel v w ω * Ft t (xb, v) * Ft t (xb, w)) =
              ENNReal.ofReal |inner ℝ (v - w) (ω : Velocity)| *
                (ENNReal.ofReal (Ft t (xb, v)) * ENNReal.ofReal (Ft t (xb, w))) := by
          intro ω
          have hk : 0 ≤ collisionKernel v w ω := abs_nonneg _
          rw [mul_assoc, ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (hF0 _ _)]
          rfl
        refine (lintegral_congr fun ω => hpt ω).trans ?_
        rw [lintegral_mul_const' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        rw [sphereArea, ClosureBz.lintegral_abs_inner_sphere (v - w),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
        ring
    _ = ENNReal.ofReal (Ft t (xb, v)) * (ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ w, ENNReal.ofReal (‖v - w‖ * Ft t (xb, w))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### Transport of finiteness to reader A's space-time measure -/

theorem measurable_liftA : Measurable ClosureBz.ATorus.liftA :=
  ClosureBz.ATorus.measurePreserving_liftA.measurable

/-- A measurable `K` on frozen space-time whose `∫⁻` over `boundedTimes T` is finite whenever
`T ≥ 0` gives, for every `T`, an AE-measurable function `q ↦ K (q.1, liftA q.2)` with finite
`∫⁻` on reader A's `μST (Icc 0 T)` (for `T < 0` the measure is zero). -/
theorem reader_finite {T : ℝ} {K : SpaceTimePhase → ℝ≥0∞} (hK : Measurable K)
    (hfin : 0 ≤ T → ∫⁻ p in boundedTimes T, K p < ⊤) :
    AEMeasurable (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => K (q.1, ClosureBz.ATorus.liftA q.2))
        (ReaderBzA.μST (Icc 0 T)) ∧
      (∫⁻ q, K (q.1, ClosureBz.ATorus.liftA q.2) ∂(ReaderBzA.μST (Icc 0 T))) < ⊤ := by
  refine ⟨(hK.comp (measurable_fst.prodMk (measurable_liftA.comp measurable_snd))).aemeasurable,
    ?_⟩
  rcases le_or_gt 0 T with hT | hT
  · rw [(ClosureBz.ATorus.measurePreserving_liftAST (Icc 0 T)).lintegral_comp hK,
      ← ClosureBz.CollA.restrict_boundedTimes]
    exact hfin hT
  · unfold ReaderBzA.μST
    rw [Icc_eq_empty (not_le.mpr hT), Measure.restrict_empty, Measure.zero_prod,
      lintegral_zero_measure]
    exact ENNReal.zero_lt_top

/-! ### Target 1: the first conjunct of `ReaderBzA.ClauseII F0A FA` -/

theorem clauseII_collision {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ T : ℝ,
      (AEMeasurable (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qplus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)) (ReaderBzA.μST (Icc 0 T)) ∧
        (∫⁻ p, ReaderBzA.Qplus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)
          ∂(ReaderBzA.μST (Icc 0 T))) < ⊤) ∧
      (AEMeasurable (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qminus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)) (ReaderBzA.μST (Icc 0 T)) ∧
        (∫⁻ p, ReaderBzA.Qminus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)
          ∂(ReaderBzA.μST (Icc 0 T))) < ⊤) := by
  intro T
  have hrd := ClosureBz.CollA.measurable_relativeDensity hFm
  have hden : ∀ (t : ℝ) (x v : ReaderBzA.E),
      ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
          Ft t (torusProjection x, v)) t x) v) =
        1 + ENNReal.ofReal (relativeDensity Ft t (ClosureBz.ATorus.liftA (x, v))) := by
    intro t x v
    rw [G_eq, ENNReal.ofReal_add zero_le_one (ClosureBz.CollA.relativeDensity_nonneg hF0 _ _),
      ENNReal.ofReal_one]
  constructor
  · have e : (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qplus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)) =
        fun q => (fun p : SpaceTimePhase => ClosureBz.CollA.gainK Ft p /
          (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.ATorus.liftA q.2) := by
      funext p
      rw [Qplus_eq, hden]
    rw [e]
    refine reader_finite ((ClosureBz.CollA.measurable_gainK hFm).div
      (measurable_const.add hrd.ennreal_ofReal)) fun hT => ?_
    refine ClosureBz.CollA.lintegral_lt_top_of_slices
      ((ClosureBz.CollA.measurable_gainK hFm).div (measurable_const.add hrd.ennreal_ofReal))
      (hA.gain_integrable T hT) ?_
    filter_upwards [ClosureBz.CollA.slices_Ft hA hFm hF0 hFe T hT] with t ht
    filter_upwards [ht] with z hz
    show ClosureBz.CollA.gainK Ft (t, z) / (1 + ENNReal.ofReal (relativeDensity Ft t z)) = _
    rw [hz.1, ← hz.2.2,
      ClosureBz.CollA.ofReal_div_one_add (ClosureBz.CollA.relativeDensity_nonneg hF0 t z)]
  · have e : (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qminus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2 /
            ENNReal.ofReal (1 + ReaderBzA.G ((fun (t : ℝ) (x v : ReaderBzA.E) =>
              Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2)) =
        fun q => (fun p : SpaceTimePhase => ClosureBz.CollA.lossK Ft p /
          (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.ATorus.liftA q.2) := by
      funext p
      rw [Qminus_eq hFm hF0, hden]
    rw [e]
    refine reader_finite ((ClosureBz.CollA.measurable_lossK hFm).div
      (measurable_const.add hrd.ennreal_ofReal)) fun hT => ?_
    refine ClosureBz.CollA.lintegral_lt_top_of_slices
      ((ClosureBz.CollA.measurable_lossK hFm).div (measurable_const.add hrd.ennreal_ofReal))
      (hA.loss_integrable T hT) ?_
    filter_upwards [ClosureBz.CollA.slices_Ft hA hFm hF0 hFe T hT] with t ht
    filter_upwards [ht] with z hz
    show ClosureBz.CollA.lossK Ft (t, z) / (1 + ENNReal.ofReal (relativeDensity Ft t z)) = _
    rw [hz.2.1, ← hz.2.2,
      ClosureBz.CollA.ofReal_div_one_add (ClosureBz.CollA.relativeDensity_nonneg hF0 t z)]

/-! ### Target 2: `ReaderBzA.GainLossIntegrable FA T` from `StrongEarly T F` -/

theorem gainLossIntegrable {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (T : ℝ) (hS : StrongEarly T F) :
    ReaderBzA.GainLossIntegrable
      (fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) T := by
  have hT : 0 ≤ T := hS.positive_time.le
  have hsl := ClosureBz.CollA.slices_Ft hA hFm hF0 hFe T hT
  unfold ReaderBzA.GainLossIntegrable
  constructor
  · have e : (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qplus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2) =
        fun q => ClosureBz.CollA.gainK Ft (q.1, ClosureBz.ATorus.liftA q.2) := by
      funext p
      rw [Qplus_eq]
    rw [e]
    refine reader_finite (ClosureBz.CollA.measurable_gainK hFm) fun _ => ?_
    refine ClosureBz.CollA.lintegral_lt_top_of_slices (ClosureBz.CollA.measurable_gainK hFm)
      hS.gain_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.1
  · have e : (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) =>
          ReaderBzA.Qminus ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v))
              p.1 p.2.1) p.2.2) =
        fun q => ClosureBz.CollA.lossK Ft (q.1, ClosureBz.ATorus.liftA q.2) := by
      funext p
      rw [Qminus_eq hFm hF0]
    rw [e]
    refine reader_finite (ClosureBz.CollA.measurable_lossK hFm) fun _ => ?_
    refine ClosureBz.CollA.lintegral_lt_top_of_slices (ClosureBz.CollA.measurable_lossK hFm)
      hS.loss_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.2.1

/-- Assembly check: with target 1, `ReaderBzA.ClauseII` reduces to its renormalized-equation
conjunct (for any datum `F₀`). -/
theorem clauseII_of {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (F₀ : ReaderBzA.E → ReaderBzA.E → ℝ)
    (hR : ∀ β : ℝ → ℝ, ReaderBzA.AdmissibleBeta β → ∀ φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ,
      ReaderBzA.AdmissibleTest φ → ReaderBzA.RenormalizedEq F₀
        (fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) β φ) :
    ReaderBzA.ClauseII F₀ (fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) :=
  ⟨clauseII_collision hA hFm hF0 hFe, hR⟩

end ClosureBz.ACollA

#print axioms ClosureBz.ACollA.M_eq
#print axioms ClosureBz.ACollA.G_eq
#print axioms ClosureBz.ACollA.Qplus_eq
#print axioms ClosureBz.ACollA.Qminus_eq
#print axioms ClosureBz.ACollA.reader_finite
#print axioms ClosureBz.ACollA.clauseII_collision
#print axioms ClosureBz.ACollA.gainLossIntegrable
#print axioms ClosureBz.ACollA.clauseII_of
