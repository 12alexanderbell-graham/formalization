import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BFiber
import Closure.BColl
import Closure.BRenorm
import Closure.ATorus

/-!
# W12 `ARenorm` (run 2026-12-09T1828Z, wave 3): reader A's renormalized equation

Target `renorm_clauseA`: for every admissible `β` and every admissible test `φ`,
`ReaderBzA.RenormalizedEq F0A FA β φ` (integrable bulk, integrable initial term, the equation),
with `FA = fun t x v => Ft t (torusProjection x, v)` and `F0A = fun x v => g₀ (torusProjection x, v)`,
from a frozen `AdmissibleGlobal f₀ F`, a good representative `Ft` (`hFm`, `hF0`, `hFe`) and a
datum representative `g₀` (`hgm`, `hg0`, `hgf`).

## Plan
0. `Test.renorm_of` turns `β` into a frozen `b : Renormalization` with `b.toFun = β` and
   `derivWithin b.toFun (Ici 0) = deriv β` on `[0,∞)`.
1. Test function (`psiA`): `ψ.toFun t x̄ v := chi t * φ (t, (torusRepresentative x̄, v))`.
   Periodicity (`rep_proj_eq`: `torusRepresentative (torusProjection y) = y + lat k`) makes the lift
   `p ↦ chi p.1 * φ p`, smooth; it vanishes for `t ≥ T`, `‖v‖ ≥ R`, `t ≤ -2`.
   For `t ≥ -1`: `ψ.toFun t (torusProjection x) v = φ (t,(x,v))` (every `x`).
   For `t ≥ 0`, `x ∈ cube`: `ψ.transportDerivative t (torusProjection x, v) = dt φ p + vgradx φ p`
   (`torusRepresentative (torusProjection x) = x`, `chi = 1` near `t`, linearity of `fderiv`).
2. Collision: `M = maxwellian`; `(Qplus (FA t x) v).toReal = gain (Ft t) (torusProjection x) v` and
   `(Qminus (FA t x) v).toReal = loss …` with no integrability hypothesis (nonnegative measurable
   fibers: Bochner integral = `toReal` of the lintegral; the loss uses the sphere average
   `ClosureBz.lintegral_abs_inner_sphere`).
3. Pointwise (`t ≥ 0`, `x ∈ cube`) reader A's bulk at `(t,(x,v))` equals
   `renormalizedIntegrand Ft b ψ (t, liftA (x,v))`; hence a.e. on `μST (Ici 0)`.
4. `Renorm.renorm_ae_eq` (`R_F =ᵐ R_Ft` on nonnegative times) and `Renorm.measurable_renorm_Ft`;
   transport by `ATorus.measurePreserving_liftAST (Ici 0)`: integrability of the bulk from the frozen
   `renormalized_integrable`, and `∫ bulk = ∫_{t ≥ 0} R_F`.
5. Initial term: equal to `H ∘ liftA` with `H z = maxwellian z.2 * β (g₀ z / maxwellian z.2) *
   ψ.toFun 0 z.1 z.2`; `H` is integrable since `|β y| ≤ C y` (`y ≥ 0`, mean value),
   `|ψ.toFun 0| ≤ B` (continuity on a compact set and the velocity cutoff), `g₀` integrable;
   `integral_liftA`, then `hgf`. The frozen `renormalized_equation hA b ψ` closes the equation.
-/

noncomputable section

namespace ClosureBz.ARenorm

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal

/-! ### Periodicity -/

theorem rep_proj_eq (y : ReaderBzA.E) : ∃ k : Fin 3 → ℤ,
    torusRepresentative (torusProjection y) = y + ReaderBzA.lat k := by
  choose k hk using Torus.repX_piX_sub (WithLp.ofLp y)
  refine ⟨k, ?_⟩
  ext i
  rw [Torus.torusRepresentative_eq, Torus.torusProjection_eq]
  simp only [PiLp.add_apply, ReaderBzA.lat, hk]

theorem periodic_rep {α : Type*} {g : ReaderBzA.E → α} (hp : ReaderBzA.IsPeriodic g)
    (y : ReaderBzA.E) : g (torusRepresentative (torusProjection y)) = g y := by
  obtain ⟨k, hk⟩ := rep_proj_eq y
  rw [hk]
  exact hp k y

/-! ### Step 1: the frozen test function -/

section Test
variable (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ)

def psiFunA (t : ℝ) (x : Position) (v : Velocity) : ℝ :=
  Test.chi t * φ (t, (torusRepresentative x, v))

theorem psiFunA_lift (hp : ∀ t v, ReaderBzA.IsPeriodic (fun x => φ (t, (x, v)))) :
    (fun p : LiftedSpaceTimePhase => psiFunA φ p.1 (torusProjection p.2.1) p.2.2) =
      fun p => Test.chi p.1 * φ p := by
  funext p
  have h := periodic_rep (hp p.1 p.2.2) p.2.1
  simp only [psiFunA, h]

def psiA (hφ : ReaderBzA.AdmissibleTest φ) : KineticTest where
  toFun := psiFunA φ
  regular := by
    rw [psiFunA_lift φ hφ.2.1]
    exact (Test.contDiff_chi.comp contDiff_fst).mul hφ.1
  compact_time_velocity := by
    obtain ⟨T, R, hTR⟩ := hφ.2.2
    refine ⟨max (max T R) 2, lt_max_of_lt_right two_pos, fun t x v h => ?_⟩
    simp only [psiFunA]
    rcases h with h | h
    · rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht] at h
        rw [hTR t _ v (Or.inl (by
          linarith [le_max_left (max T R) 2, le_max_left T R])), mul_zero]
      · rw [abs_of_neg ht] at h
        rw [Test.chi_eq_zero (by linarith [le_max_right (max T R) 2]), zero_mul]
    · rw [hTR t _ v (Or.inr (by
        linarith [le_max_left (max T R) 2, le_max_right T R])), mul_zero]

theorem psiA_toFun (hφ : ReaderBzA.AdmissibleTest φ) (t : ℝ) (x : Position) (v : Velocity) :
    (psiA φ hφ).toFun t x v = Test.chi t * φ (t, (torusRepresentative x, v)) := rfl

theorem psiA_toFun_proj (hφ : ReaderBzA.AdmissibleTest φ) {t : ℝ} (ht : -1 ≤ t)
    (x v : ReaderBzA.E) : (psiA φ hφ).toFun t (torusProjection x) v = φ (t, (x, v)) := by
  rw [psiA_toFun, Test.chi_eq_one ht, one_mul]
  have h := periodic_rep (hφ.2.1 t v) x
  simpa only using h

theorem psiA_transport (hφ : ReaderBzA.AdmissibleTest φ) {t : ℝ} (ht : 0 ≤ t)
    {x : ReaderBzA.E} (hx : x ∈ ReaderBzA.cube) (v : ReaderBzA.E) :
    (psiA φ hφ).transportDerivative t (torusProjection x, v) =
      ReaderBzA.dt φ (t, (x, v)) + ReaderBzA.vgradx φ (t, (x, v)) := by
  show fderiv ℝ (fun p : LiftedSpaceTimePhase => psiFunA φ p.1 (torusProjection p.2.1) p.2.2)
      (t, torusRepresentative (torusProjection x), v) (1, v, 0) = _
  rw [psiFunA_lift φ hφ.2.1, ATorus.repr_proj hx]
  have hev : (fun p : LiftedSpaceTimePhase => Test.chi p.1 * φ p) =ᶠ[nhds (t, x, v)] φ := by
    have hm : {p : LiftedSpaceTimePhase | -1 < p.1} ∈ nhds ((t, x, v) : LiftedSpaceTimePhase) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (-1 : ℝ) < t; linarith)
    filter_upwards [hm] with p hp
    simp only [Test.chi_eq_one (le_of_lt hp), one_mul]
  rw [hev.fderiv_eq]
  unfold ReaderBzA.dt ReaderBzA.vgradx
  rw [← map_add]
  congr 1
  simp

theorem psiA_bound (hφ : ReaderBzA.AdmissibleTest φ) :
    ∃ B : ℝ, ∀ z : Phase, |(psiA φ hφ).toFun 0 z.1 z.2| ≤ B := by
  obtain ⟨T, R, hTR⟩ := hφ.2.2
  set K1 : Set ReaderBzA.E :=
    (WithLp.toLp 2) '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) with hK1
  have hK1c : IsCompact K1 :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hKc : IsCompact (K1 ×ˢ Metric.closedBall (0 : ReaderBzA.E) R) :=
    hK1c.prod (isCompact_closedBall _ _)
  have hcont : Continuous (fun q : ReaderBzA.E × ReaderBzA.E => φ (0, q)) :=
    hφ.1.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  rw [psiA_toFun, Test.chi_eq_one (by norm_num), one_mul]
  rcases le_or_gt R ‖z.2‖ with h | h
  · rw [hTR 0 _ z.2 (Or.inr h), abs_zero]
    exact le_max_right _ _
  · have hmem : (torusRepresentative z.1, z.2) ∈ K1 ×ˢ Metric.closedBall (0 : ReaderBzA.E) R := by
      refine ⟨⟨Torus.repX z.1, fun i _ => ?_, rfl⟩, mem_closedBall_zero_iff.2 h.le⟩
      exact Ico_subset_Icc_self (Torus.repX_mem_cube z.1 i (mem_univ i))
    have := hC _ hmem
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

end Test

/-! ### Step 2: Maxwellian and collision terms -/

theorem M_eq (v : Velocity) : ReaderBzA.M v = maxwellian v := by
  unfold ReaderBzA.M maxwellian
  rw [Real.rpow_neg (by positivity)]

theorem Qplus_toReal {f : Density} (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (xb : Position)
    (v : Velocity) : (ReaderBzA.Qplus (fun w => f (xb, w)) v).toReal = gain f xb v := by
  have hk : Continuous (fun q : Velocity × Sphere => collisionKernel v q.1 q.2) := by
    unfold collisionKernel normalComponent; fun_prop
  have hL : Continuous (fun q : Velocity × Sphere => scatterLeft v q.1 q.2) := by
    unfold scatterLeft normalComponent; fun_prop
  have hR : Continuous (fun q : Velocity × Sphere => scatterRight v q.1 q.2) := by
    unfold scatterRight normalComponent; fun_prop
  have hgm : Measurable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
      f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2)) :=
    (hk.measurable.mul (hm.comp (measurable_const.prodMk hL.measurable))).mul
      (hm.comp (measurable_const.prodMk hR.measurable))
  have hg0 : ∀ q : Velocity × Sphere, 0 ≤ collisionKernel v q.1 q.2 *
      f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2) := fun q =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf _)) (hf _)
  unfold gain
  rw [Renorm.integral_fiber_eq hg0 hgm]
  rfl

theorem Qminus_eq {f : Density} (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (xb : Position)
    (v : Velocity) : ReaderBzA.Qminus (fun w => f (xb, w)) v =
      ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
        ∂((volume : Measure Velocity).prod sphereArea) := by
  have h1 : Measurable fun q : Velocity × Sphere => f (xb, q.1) :=
    hm.comp (measurable_const.prodMk measurable_fst)
  have h2 : Measurable fun q : Velocity × Sphere => collisionKernel v q.1 q.2 := by
    unfold collisionKernel normalComponent
    exact (by fun_prop : Continuous fun q : Velocity × Sphere =>
      |inner ℝ (v - q.1) (q.2 : Velocity)|).measurable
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
        rw [lintegral_mul_const' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        rw [sphereArea, ClosureBz.lintegral_abs_inner_sphere (v - w),
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ReaderBzA.Qminus (fun w => f (xb, w)) v := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        unfold ReaderBzA.Qminus ReaderBzA.nu
        congr 2
        refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _)]

theorem Qminus_toReal {f : Density} (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (xb : Position)
    (v : Velocity) : (ReaderBzA.Qminus (fun w => f (xb, w)) v).toReal = loss f xb v := by
  have hk : Continuous (fun q : Velocity × Sphere => collisionKernel v q.1 q.2) := by
    unfold collisionKernel normalComponent; fun_prop
  have hlm : Measurable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
      f (xb, v) * f (xb, q.1)) :=
    (hk.measurable.mul measurable_const).mul (hm.comp (measurable_const.prodMk measurable_fst))
  have hl0 : ∀ q : Velocity × Sphere, 0 ≤ collisionKernel v q.1 q.2 *
      f (xb, v) * f (xb, q.1) := fun q =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf _)) (hf _)
  rw [Qminus_eq hf hm, loss, Renorm.integral_fiber_eq hl0 hlm]

/-! ### Step 3: pointwise and a.e. identification of the bulk integrand -/

/-- Reader A's bulk integrand for `F := FA`, `β`, `φ` (as in `ReaderBzA.RenormalizedEq`). -/
def bulkA (Ft : Evolution) (β : ℝ → ℝ) (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) :
    ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ := fun p =>
  ReaderBzA.M p.2.2 * β (ReaderBzA.G
      ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2) *
      (ReaderBzA.dt φ p + ReaderBzA.vgradx φ p) +
    deriv β (ReaderBzA.G
      ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2) *
      ((ReaderBzA.Qplus
          ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) p.1 p.2.1) p.2.2).toReal -
        (ReaderBzA.Qminus
          ((fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) p.1 p.2.1)
            p.2.2).toReal) * φ p

theorem bulkA_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (b : Renormalization)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z)
    (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) (hφ : ReaderBzA.AdmissibleTest φ)
    {t : ℝ} (ht : 0 ≤ t) {x : ReaderBzA.E} (hx : x ∈ ReaderBzA.cube) (v : ReaderBzA.E) :
    bulkA Ft b.toFun φ (t, (x, v)) =
      renormalizedIntegrand Ft b (psiA φ hφ) (t, ATorus.liftA (x, v)) := by
  have hm := Renorm.measurable_slice hFm t
  have hG : ReaderBzA.G (fun w => Ft t (torusProjection x, w)) v =
      Ft t (torusProjection x, v) / maxwellian v := by
    simp only [ReaderBzA.G, M_eq]
  have hP : φ (t, (x, v)) = (psiA φ hφ).toFun t (torusProjection x) v :=
    (psiA_toFun_proj φ hφ (by linarith) x v).symm
  rw [Renorm.renorm_Ft_eq hF0 b hb (psiA φ hφ)]
  show ReaderBzA.M v * b.toFun (ReaderBzA.G (fun w => Ft t (torusProjection x, w)) v) *
      (ReaderBzA.dt φ (t, (x, v)) + ReaderBzA.vgradx φ (t, (x, v))) +
    deriv b.toFun (ReaderBzA.G (fun w => Ft t (torusProjection x, w)) v) *
      ((ReaderBzA.Qplus (fun w => Ft t (torusProjection x, w)) v).toReal -
        (ReaderBzA.Qminus (fun w => Ft t (torusProjection x, w)) v).toReal) * φ (t, (x, v)) = _
  rw [hG, M_eq, Qplus_toReal (hF0 t) hm, Qminus_toReal (hF0 t) hm,
    ← psiA_transport φ hφ ht hx v, hP]
  rfl

theorem bulkA_ae_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (b : Renormalization)
    (hb : ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv b.toFun z)
    (φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ) (hφ : ReaderBzA.AdmissibleTest φ) :
    bulkA Ft b.toFun φ =ᵐ[ReaderBzA.μST (Ici 0)]
      fun s => renormalizedIntegrand Ft b (psiA φ hφ) (s.1, ATorus.liftA s.2) := by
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
  exact bulkA_eq hFm hF0 b hb φ hφ hs1 hs2 v

/-! ### Step 5: the initial term -/

theorem beta_linear (b : Renormalization) (hβ : ContDiff ℝ 1 b.toFun)
    (hC : ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv b.toFun z| ≤ C / (1 + z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 ≤ y → |b.toFun y| ≤ C * y := by
  obtain ⟨C, hC⟩ := hC
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp only [add_zero, div_one] at this
    exact (abs_nonneg _).trans this
  have hd : Differentiable ℝ b.toFun := hβ.differentiable one_ne_zero
  refine ⟨C, hC0, fun y hy => ?_⟩
  have hbd : ∀ z ∈ Ici (0 : ℝ), ‖deriv b.toFun z‖ ≤ C := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine (hC z hz).trans ?_
    rw [div_le_iff₀ (by linarith [mem_Ici.1 hz])]
    nlinarith [mem_Ici.1 hz]
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) hbd (mem_Ici.2 le_rfl) (mem_Ici.2 hy)
  rw [b.at_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy] at h
  exact h

/-! ### The target -/

theorem renorm_clauseA {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgm : Measurable g₀) (hg0 : ∀ z, 0 ≤ g₀ z) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ β : ℝ → ℝ, ReaderBzA.AdmissibleBeta β →
      ∀ φ : ℝ × (ReaderBzA.E × ReaderBzA.E) → ℝ, ReaderBzA.AdmissibleTest φ →
        ReaderBzA.RenormalizedEq (fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v))
          (fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)) β φ := by
  intro β hβ φ hφ
  obtain ⟨hβc, hβ0, hC⟩ := hβ
  obtain ⟨b, rfl, hb⟩ := Test.renorm_of β hβc hβ0 hC
  set ψ := psiA φ hφ with hψ
  have hae := bulkA_ae_eq hFm hF0 b hb φ hφ
  have hmeas := Renorm.measurable_renorm_Ft hFm hF0 b hβc hb ψ
  have hae2 := Renorm.renorm_ae_eq hA hFm hF0 hFe b hβc hb ψ
  have hint : Integrable (renormalizedIntegrand Ft b ψ)
      (((volume : Measure ℝ).restrict (Ici 0)).prod (volume : Measure Phase)) := by
    rw [← Renorm.restrict_nonneg_eq]
    exact (hA.renormalized_integrable b ψ).congr hae2
  have hmp := ATorus.measurePreserving_liftAST (Ici (0 : ℝ))
  -- the bulk
  have hbulkI : Integrable (bulkA Ft b.toFun φ) (ReaderBzA.μST (Ici 0)) :=
    (hmp.integrable_comp_of_integrable hint).congr hae.symm
  have hbulk : ∫ p, bulkA Ft b.toFun φ p ∂(ReaderBzA.μST (Ici 0)) =
      ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p := by
    calc _ = ∫ s, renormalizedIntegrand Ft b ψ (s.1, ATorus.liftA s.2)
            ∂(ReaderBzA.μST (Ici 0)) := integral_congr_ae hae
      _ = ∫ p, renormalizedIntegrand Ft b ψ p
            ∂(Measure.map (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => (q.1, ATorus.liftA q.2))
              (ReaderBzA.μST (Ici 0))) :=
          (integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand Ft b ψ p := by
          rw [hmp.map_eq, Renorm.restrict_nonneg_eq]
      _ = ∫ p in nonnegativeTimes, renormalizedIntegrand F b ψ p :=
          integral_congr_ae hae2.symm
  -- the initial term
  set H : Phase → ℝ := fun z => maxwellian z.2 * b.toFun (g₀ z / maxwellian z.2) *
    ψ.toFun 0 z.1 z.2 with hHdef
  have hinit : (fun q : ReaderBzA.E × ReaderBzA.E => ReaderBzA.M q.2 *
      b.toFun ((fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v)) q.1 q.2 / ReaderBzA.M q.2) *
        φ (0, q)) = fun q => H (ATorus.liftA q) := by
    funext q
    have hP : ψ.toFun 0 (torusProjection q.1) q.2 = φ (0, (q.1, q.2)) :=
      psiA_toFun_proj φ hφ (by norm_num) q.1 q.2
    simp only [hHdef, ATorus.liftA, M_eq, hP]
  have hHI : Integrable H := by
    obtain ⟨C, hC0, hCb⟩ := beta_linear b hβc hC
    obtain ⟨B, hB⟩ := psiA_bound φ hφ
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0 : Phase))
    have hg : Integrable g₀ := (Pieces.integrable_of_datum hA.datum).congr hgf.symm
    have hMm : Measurable fun z : Phase => maxwellian z.2 :=
      Pieces.measurable_maxwellian.comp measurable_snd
    have hψm : Measurable fun z : Phase => ψ.toFun 0 z.1 z.2 :=
      (Renorm.measurable_test ψ).comp (measurable_const.prodMk measurable_id)
    have hHm : Measurable H :=
      (hMm.mul (hβc.continuous.measurable.comp (hgm.div hMm))).mul hψm
    refine (hg.const_mul (C * B)).mono' hHm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have hM := Pieces.maxwellian_pos z.2
    have hy : 0 ≤ g₀ z / maxwellian z.2 := div_nonneg (hg0 z) hM.le
    rw [Real.norm_eq_abs, hHdef]
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hM]
    calc maxwellian z.2 * |b.toFun (g₀ z / maxwellian z.2)| * |ψ.toFun 0 z.1 z.2|
        ≤ maxwellian z.2 * (C * (g₀ z / maxwellian z.2)) * B := by
          gcongr
          · exact hCb _ hy
          · exact hB z
      _ = C * B * g₀ z := by field_simp
  refine ⟨hbulkI, ?_, ?_⟩
  · rw [hinit]
    exact (ATorus.integrable_liftA_iff H).2 hHI
  · have hI : (∫ q, ReaderBzA.M q.2 *
        b.toFun ((fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v)) q.1 q.2 /
          ReaderBzA.M q.2) * φ (0, q) ∂(ReaderBzA.μΩ)) =
        ∫ z, maxwellian z.2 * b.toFun (f₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2 := by
      rw [hinit, ATorus.integral_liftA H]
      refine integral_congr_ae ?_
      filter_upwards [hgf] with z hz
      simp only [hHdef, hz]
    have hfr := hA.renormalized_equation b ψ
    show (∫ p, bulkA Ft b.toFun φ p ∂(ReaderBzA.μST (Ici 0))) + _ = 0
    rw [hbulk, hI]
    exact hfr

end ClosureBz.ARenorm

#print axioms ClosureBz.ARenorm.rep_proj_eq
#print axioms ClosureBz.ARenorm.psiA_transport
#print axioms ClosureBz.ARenorm.psiA_bound
#print axioms ClosureBz.ARenorm.Qplus_toReal
#print axioms ClosureBz.ARenorm.Qminus_toReal
#print axioms ClosureBz.ARenorm.bulkA_ae_eq
#print axioms ClosureBz.ARenorm.beta_linear
#print axioms ClosureBz.ARenorm.renorm_clauseA
