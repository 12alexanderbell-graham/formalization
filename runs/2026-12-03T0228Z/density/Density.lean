import Closure.Conductivity
import Closure.ConductivityMollify

/-!
# `DensityBridge` proved (O125, target O, run 2026-12-03T0228Z, auditor role)

`ConductivityClosure.DensityBridge` (run 2026-12-03T0028Z, stated as a named missing fact): on the
ball `B(0,3)` of `ℝ³`, a pair `(u, G)` in `L²(B)` with `G` the weak gradient of `u` (tested against
smooth compactly supported functions with support in `B`) has its jet in the frozen `H1Space`
(the `L²(B)`-closure of jets of smooth functions on `ℝ³`).

Proof (dilation plus mollification): extend `u`, `G` by zero to `ũ`, `G̃ ∈ L²(ℝ³)`; with
`t_n = 1 - 1/(n+2)` and a normed bump `φ_n` of outer radius `1/(n+2)`,
`f_n(x) = (φ_n ⋆ ũ)(t_n x)` is smooth on `ℝ³`, and for `x ∈ B` its gradient is
`t_n (φ_n ⋆ G̃)(t_n x)`: the point `t_n x` is at distance more than `1/(n+2)` from the sphere, so
`z ↦ φ_n(t_n x - z)` is a test function of `B` and the weak-gradient identity moves the derivative
from the bump onto `u`. Each component tends to its limit in `L²(ℝ³)` by
`DensityCore.tendsto_approx` (Young's inequality in `L²`, a dilation bound, and density of compactly
supported continuous functions), so the jets of `f_n` tend to the jet of `(u, G)` in `L²(B)`, and
`H1Space` is closed.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open OAI.ScalarConductivity
open scoped ENNReal Convolution

noncomputable section

namespace ConductivityDensity

open ConductivityClosure DensityCore

/-! ## The sequences -/

def tSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

def rSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem rSeq_pos (n : ℕ) : 0 < rSeq n := by unfold rSeq; positivity

def bump (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := rSeq n / 2
  rOut := rSeq n
  rIn_pos := by have := rSeq_pos n; positivity
  rIn_lt_rOut := by have := rSeq_pos n; linarith

theorem rSeq_le_half (n : ℕ) : rSeq n ≤ 1 / 2 := by
  unfold rSeq
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tSeq_mem (n : ℕ) : tSeq n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have h1 := rSeq_pos n
  have h2 := rSeq_le_half n
  unfold tSeq
  change 1 - rSeq n ∈ _
  constructor <;> linarith

theorem tendsto_rSeq : Tendsto rSeq atTop (𝓝 0) := by
  unfold rSeq
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem tendsto_tSeq : Tendsto tSeq atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_rSeq
  rw [sub_zero] at this
  exact this

theorem abs_tSeq_le (n : ℕ) : |tSeq n| ≤ 1 := by
  have := tSeq_mem n
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- The margin: from `t_n x` with `x ∈ B`, a step shorter than `rSeq n` stays in `B`. -/
theorem margin {n : ℕ} {x s : R3} (hx : x ∈ ball) (hs : ‖s‖ ≤ rSeq n) :
    tSeq n • x - s ∈ ball := by
  have hx' : ‖x‖ < 3 := by simpa [ball] using hx
  have ht := tSeq_mem n
  have h1 := rSeq_pos n
  have : ‖tSeq n • x‖ = tSeq n * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])]
  show tSeq n • x - s ∈ Metric.ball (0 : R3) 3
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖tSeq n • x - s‖ ≤ ‖tSeq n • x‖ + ‖s‖ := norm_sub_le _ _
    _ < tSeq n * 3 + rSeq n := by
      rw [this]; exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' (by linarith [ht.1])) hs
    _ ≤ 3 := by unfold tSeq; change (1 - rSeq n) * 3 + rSeq n ≤ 3; nlinarith

theorem mball : MeasurableSet ball := measurableSet_ball

theorem closedBall_sub_ball {n : ℕ} {x : R3} (hx : x ∈ ball) :
    Metric.closedBall (tSeq n • x) (bump n).rOut ⊆ ball := by
  intro z hz
  have hz' : ‖tSeq n • x - z‖ ≤ rSeq n := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hz
    exact hz
  have := margin hx hz'
  simpa using this

/-! ## Convolution with a bump: values and derivatives as integrals in the second variable -/

section Bump

variable (φ : ContDiffBump (0 : R3))

theorem conv_swap (h : R3 → ℝ) (y : R3) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) y = ∫ z, φ.normed volume (y - z) * h z := by
  rw [convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul]

theorem fderiv_conv_apply {h : R3 → ℝ} (hh : LocallyIntegrable h volume) (y v : R3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) y v =
      ∫ z, fderiv ℝ (φ.normed volume) (y - z) v * h z := by
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hd := (φ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    hc1 hh y
  rw [hd.fderiv, convolution_def]
  have hint := ((φ.hasCompactSupport_normed (μ := volume)).fderiv (𝕜 := ℝ)).convolutionExists_left
    (precompL R3 (lsmul ℝ ℝ)) (hc1.continuous_fderiv (by first | exact le_rfl | exact one_ne_zero)) hh y
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [precompL_apply, lsmul_apply, smul_eq_mul]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_cancel]

theorem isTest_shift {y : R3} (hy : Metric.closedBall y φ.rOut ⊆ ball) :
    IsTest (fun z => φ.normed volume (y - z)) := by
  have hsupp : Function.support (fun z => φ.normed volume (y - z)) ⊆ Metric.closedBall y φ.rOut := by
    intro z hz
    have : y - z ∈ Function.support (φ.normed volume) := hz
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
    exact this.le
  refine ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_, ?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall y φ.rOut)
      (fun z hz => Function.notMem_support.1 (fun h => hz (hsupp h)))
  · exact (closure_minimal hsupp Metric.isClosed_closedBall).trans hy

theorem fderiv_shift (y z v : R3) :
    fderiv ℝ (fun z => φ.normed volume (y - z)) z v = -(fderiv ℝ (φ.normed volume) (y - z) v) := by
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hd : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (y - z)) (y - z) :=
    ((hc1.differentiable (by first | exact le_rfl | exact one_ne_zero)) (y - z)).hasFDerivAt
  have := hd.comp z ((hasFDerivAt_id z).const_sub y)
  rw [show (fun z => φ.normed volume (y - z)) = φ.normed volume ∘ HSub.hSub y from rfl,
    this.fderiv]
  simp

/-- The weak-gradient identity moves the derivative from the bump onto `u`. -/
theorem grad_conv {u : R3 → ℝ} {G : R3 → R3}
    (hloc : LocallyIntegrable (ball.indicator u) volume)
    (hw : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G x j * ψ x)
    {y : R3} (hy : Metric.closedBall y φ.rOut ⊆ ball) (j : Fin 3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] ball.indicator u) y
        (EuclideanSpace.single j 1) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] ball.indicator (fun z => G z j)) y := by
  rw [fderiv_conv_apply φ hloc, conv_swap]
  have key := hw _ (isTest_shift φ hy) j
  simp_rw [fderiv_shift φ y] at key
  simp only [mul_neg, integral_neg, neg_inj] at key
  have e1 : (fun z => fderiv ℝ (φ.normed volume) (y - z) (EuclideanSpace.single j 1) *
      ball.indicator u z) = ball.indicator (fun z => u z *
        fderiv ℝ (φ.normed volume) (y - z) (EuclideanSpace.single j 1)) := by
    funext z
    by_cases hz : z ∈ ball <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, mul_comm]
  have e2 : (fun z => φ.normed volume (y - z) * ball.indicator (fun z => G z j) z) =
      ball.indicator (fun z => G z j * φ.normed volume (y - z)) := by
    funext z
    by_cases hz : z ∈ ball <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, mul_comm]
  rw [e1, e2, integral_indicator mball, integral_indicator mball]
  exact key

end Bump

/-! ## Small vector facts -/

theorem gradient_apply (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient f x, EuclideanSpace.inner_single_right]
  simp

theorem norm_R3_le (v : R3) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ + ‖v 2‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 := norm_nonneg (v 0)
  have h1 := norm_nonneg (v 1)
  have h2 := norm_nonneg (v 2)
  calc √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) ≤ √((‖v 0‖ + ‖v 1‖ + ‖v 2‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = ‖v 0‖ + ‖v 1‖ + ‖v 2‖ := Real.sqrt_sq (by positivity)

theorem eLpNorm_R3_le {μ : Measure R3} (F : R3 → R3) (hFm : AEStronglyMeasurable F μ)
    (hF : ∀ j : Fin 3, AEStronglyMeasurable (fun x => F x j) μ) :
    eLpNorm F 2 μ ≤ eLpNorm (fun x => F x 0) 2 μ + eLpNorm (fun x => F x 1) 2 μ +
      eLpNorm (fun x => F x 2) 2 μ := by
  have m0 := (hF 0).norm
  have m1 := (hF 1).norm
  have m2 := (hF 2).norm
  have hb : ∀ x, ‖F x‖ ≤ ‖((fun x => ‖F x 0‖) + (fun x => ‖F x 1‖) + (fun x => ‖F x 2‖)) x‖ := by
    intro x
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_R3_le (F x)
  have n0 : eLpNorm (fun x => ‖F x 0‖) 2 μ = eLpNorm (fun x => F x 0) 2 μ := by
    first | exact eLpNorm_norm _ (hF 0) | exact eLpNorm_norm _
  have n1 : eLpNorm (fun x => ‖F x 1‖) 2 μ = eLpNorm (fun x => F x 1) 2 μ := by
    first | exact eLpNorm_norm _ (hF 1) | exact eLpNorm_norm _
  have n2 : eLpNorm (fun x => ‖F x 2‖) 2 μ = eLpNorm (fun x => F x 2) 2 μ := by
    first | exact eLpNorm_norm _ (hF 2) | exact eLpNorm_norm _
  calc eLpNorm F 2 μ
      ≤ eLpNorm ((fun x => ‖F x 0‖) + (fun x => ‖F x 1‖) + (fun x => ‖F x 2‖)) 2 μ := by
        first | exact eLpNorm_mono hb | exact eLpNorm_mono hFm hb
    _ ≤ eLpNorm ((fun x => ‖F x 0‖) + (fun x => ‖F x 1‖)) 2 μ + eLpNorm (fun x => ‖F x 2‖) 2 μ := by
        first | exact eLpNorm_add_le (by norm_num) | exact eLpNorm_add_le (m0.add m1) m2 (by norm_num)
    _ ≤ eLpNorm (fun x => ‖F x 0‖) 2 μ + eLpNorm (fun x => ‖F x 1‖) 2 μ +
          eLpNorm (fun x => ‖F x 2‖) 2 μ := by
        gcongr
        first | exact eLpNorm_add_le (by norm_num) | exact eLpNorm_add_le m0 m1 (by norm_num)
    _ = _ := by rw [n0, n1, n2]

/-! ## The approximants `f_n` -/

/-- Mollification by the `n`-th bump. -/
def conv (n : ℕ) (h : R3 → ℝ) : R3 → ℝ := (bump n).normed volume ⋆[lsmul ℝ ℝ, volume] h

/-- `f_n(x) = (φ_n ⋆ ũ)(t_n x)`, with `ũ` the extension of `u` by zero. -/
def fn (n : ℕ) (u : R3 → ℝ) : R3 → ℝ := fun x => conv n (ball.indicator u) (tSeq n • x)

theorem fn_eq (n : ℕ) (u : R3 → ℝ) :
    fn n u = approxOp volume (tSeq n) 1 (bump n) (ball.indicator u) := by
  funext x
  simp [fn, approxOp, conv]

theorem contDiff_conv (n : ℕ) {h : R3 → ℝ} (hloc : LocallyIntegrable h volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (conv n h) :=
  ((bump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    (bump n).contDiff_normed hloc

theorem contDiff_fn (n : ℕ) {u : R3 → ℝ} (hloc : LocallyIntegrable (ball.indicator u) volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fn n u) :=
  (contDiff_conv n hloc).comp (contDiff_const_smul (tSeq n))

theorem gradient_fn (n : ℕ) {u : R3 → ℝ} {G : R3 → R3}
    (hloc : LocallyIntegrable (ball.indicator u) volume)
    (hw : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x in ball, G x j * ψ x)
    {x : R3} (hx : x ∈ ball) (j : Fin 3) :
    gradient (fn n u) x j =
      approxOp volume (tSeq n) (tSeq n) (bump n) (ball.indicator (fun z => G z j)) x := by
  rw [gradient_apply]
  have hC : Differentiable ℝ (conv n (ball.indicator u)) :=
    (contDiff_conv n hloc).differentiable (by first | exact le_top | simp)
  have hd := (hC (tSeq n • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (tSeq n))
  have e : fn n u = conv n (ball.indicator u) ∘ HSMul.hSMul (tSeq n) := rfl
  rw [e, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [conv, grad_conv (bump n) hloc hw (closedBall_sub_ball hx) j]
  simp [approxOp]

/-! ## The bridge -/

/-- `MemLp` from measurability and a finite norm (portable across the two `MemLp` definitions). -/
theorem mkMemLp {E : Type*} [NormedAddCommGroup E] {μ : Measure R3} {f : R3 → E}
    (hm : AEStronglyMeasurable f μ) (hlt : eLpNorm f 2 μ < ⊤) : MemLp f 2 μ := by
  first | exact ⟨hm, hlt⟩ | exact (fun _ => hlt) hm

theorem memLp_approxOp {c : ℝ} (hc : |c| ≤ 1) (n : ℕ) {h : R3 → ℝ} (hm : StronglyMeasurable h)
    (h2 : MemLp h 2 volume) : MemLp (approxOp volume (tSeq n) c (bump n) h) 2 volume :=
  mkMemLp (continuous_approxOp volume _ _ _ (h2.locallyIntegrable (by norm_num))).aestronglyMeasurable
    (lt_of_le_of_lt (eLpNorm_approxOp_le volume (tSeq_mem n).1 hc (bump n) hm h2)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2.eLpNorm_lt_top))

theorem memLp_ball {f : R3 → ℝ} (hf : MemLp f 2 volume) : MemLp f 2 ballMeasure := hf.restrict ball

theorem eLpNorm_ball_le (f : R3 → ℝ) : eLpNorm f 2 ballMeasure ≤ eLpNorm f 2 volume :=
  eLpNorm_mono_measure f Measure.restrict_le_self

/-- **The density bridge of run 2026-12-03T0028Z, proved.** -/
theorem densityBridge : DensityBridge := by
  intro u G h hu hG hw
  -- strongly measurable representatives
  set u' := hu.aestronglyMeasurable.mk u with hu'def
  set G' := hG.aestronglyMeasurable.mk G with hG'def
  have hu'm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hG'm : StronglyMeasurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hue : u =ᵐ[ballMeasure] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hGe : G =ᵐ[ballMeasure] G' := hG.aestronglyMeasurable.ae_eq_mk
  have hu'2 : MemLp u' 2 ballMeasure := hu.ae_eq hue
  have hG'2 : MemLp G' 2 ballMeasure := hG.ae_eq hGe
  have hw' : ∀ ψ : R3 → ℝ, IsTest ψ → ∀ j : Fin 3,
      ∫ x in ball, u' x * fderiv ℝ ψ x (EuclideanSpace.single j 1) =
        -∫ x in ball, G' x j * ψ x := by
    intro ψ hψ j
    have e1 : ∫ x in ball, u' x * fderiv ℝ ψ x (EuclideanSpace.single j 1) =
        ∫ x in ball, u x * fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
      integral_congr_ae (by filter_upwards [hue] with x hx; rw [hx])
    have e2 : ∫ x in ball, G' x j * ψ x = ∫ x in ball, G x j * ψ x :=
      integral_congr_ae (by filter_upwards [hGe] with x hx; rw [hx])
    rw [e1, e2]
    exact hw ψ hψ j
  -- extensions by zero
  set U : R3 → ℝ := ball.indicator u' with hUdef
  set Gj : Fin 3 → R3 → ℝ := fun j => ball.indicator (fun z => G' z j) with hGjdef
  have hUm : StronglyMeasurable U := hu'm.indicator mball
  have hGjm : ∀ j, StronglyMeasurable (Gj j) := fun j =>
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hG'm).indicator mball
  have hU2 : MemLp U 2 volume := by
    first
    | exact (memLp_indicator_iff_restrict mball.nullMeasurableSet).2 hu'2
    | exact (memLp_indicator_iff_restrict mball).2 hu'2
  have hGj2 : ∀ j, MemLp (Gj j) 2 volume := fun j => by
    have hc := (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp_memLp' hG'2
    first
    | exact (memLp_indicator_iff_restrict mball.nullMeasurableSet).2 hc
    | exact (memLp_indicator_iff_restrict mball).2 hc
  have hUloc : LocallyIntegrable U volume := hU2.locallyIntegrable (by norm_num)
  -- the four component limits
  have hr : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := tendsto_rSeq
  have T0 := tendsto_approx volume bump tSeq (fun _ => 1) hr tSeq_mem tendsto_tSeq
    (fun _ => by simp) tendsto_const_nhds hUm hU2
  have TG := fun j => tendsto_approx volume bump tSeq tSeq hr tSeq_mem tendsto_tSeq abs_tSeq_le
    tendsto_tSeq (hGjm j) (hGj2 j)
  -- notation for the approximants
  set A0 : ℕ → R3 → ℝ := fun n => approxOp volume (tSeq n) 1 (bump n) U with hA0
  set AG : ℕ → Fin 3 → R3 → ℝ := fun n j => approxOp volume (tSeq n) (tSeq n) (bump n) (Gj j)
    with hAG
  have mA0 : ∀ n, MemLp (A0 n) 2 volume := fun n =>
    memLp_approxOp (by simp) n hUm hU2
  have mAG : ∀ n j, MemLp (AG n j) 2 volume := fun n j =>
    memLp_approxOp (abs_tSeq_le n) n (hGjm j) (hGj2 j)
  -- the difference of jets, on the ball
  set D : ℕ → R3 → R3 := fun n x => WithLp.toLp 2 (fun j => AG n j x - Gj j x) with hD
  have hjet : ∀ n, smoothJet (fn n u') - jet u G =ᵐ[ballMeasure] jet (A0 n - U) (D n) := by
    intro n
    have hball : ∀ᵐ x ∂ballMeasure, x ∈ ball := ae_restrict_mem mball
    filter_upwards [hball, hue, hGe] with x hx hux hGx
    rw [smoothJet_eq_jet, ← jet_sub]
    unfold jet
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cases_zero, Pi.sub_apply, hux, fn_eq, A0, U, Set.indicator_of_mem hx]
    · simp only [Fin.cases_succ, Pi.sub_apply, D, hGx, WithLp.ofLp_sub]
      rw [gradient_fn n hUloc hw' hx j]
      simp [AG, Gj, Set.indicator_of_mem hx]
  -- the bound by the four component errors
  have mBall0 : ∀ n, MemLp (A0 n - U) 2 ballMeasure := fun n => memLp_ball ((mA0 n).sub hU2)
  have comp : ∀ n j, (fun x => D n x j) = AG n j - Gj j := fun n j => by funext x; simp [D]
  have mBallD : ∀ n, MemLp (D n) 2 ballMeasure := fun n =>
    memLp_of_components (μ := ballMeasure) (D n) (fun j => by
      rw [comp n j]; exact memLp_ball ((mAG n j).sub (hGj2 j)))
  have bound : ∀ n, eLpNorm (smoothJet (fn n u') - jet u G) 2 ballMeasure ≤
      eLpNorm (A0 n - U) 2 volume + (eLpNorm (AG n 0 - Gj 0) 2 volume +
        eLpNorm (AG n 1 - Gj 1) 2 volume + eLpNorm (AG n 2 - Gj 2) 2 volume) := by
    intro n
    rw [eLpNorm_congr_ae (hjet n)]
    refine (eLpNorm_jet_le (mBall0 n) (mBallD n)).trans ?_
    gcongr
    · first | exact eLpNorm_ball_le _ | exact Measure.restrict_le_self
    · refine (eLpNorm_R3_le (D n) (mBallD n).aestronglyMeasurable (fun j => by
        rw [comp n j]; exact (memLp_ball ((mAG n j).sub (hGj2 j))).aestronglyMeasurable)).trans ?_
      rw [comp n 0, comp n 1, comp n 2]
      gcongr <;> first | exact eLpNorm_ball_le _ | exact Measure.restrict_le_self
  have hlim : Tendsto (fun n => eLpNorm (A0 n - U) 2 volume + (eLpNorm (AG n 0 - Gj 0) 2 volume +
        eLpNorm (AG n 1 - Gj 1) 2 volume + eLpNorm (AG n 2 - Gj 2) 2 volume)) atTop (𝓝 0) := by
    simpa using T0.add (((TG 0).add (TG 1)).add (TG 2))
  have htend : Tendsto (fun n => eLpNorm (smoothJet (fn n u') - jet u G) 2 ballMeasure) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => by simp) bound
  -- the jets of `f_n` are in `H1Space` and converge to the jet of `(u, G)`
  have hm : ∀ n, MemLp (smoothJet (fn n u')) 2 ballMeasure := by
    intro n
    have e : jet u G + jet (A0 n - U) (D n) =ᵐ[ballMeasure] smoothJet (fn n u') := by
      filter_upwards [hjet n] with x hx
      rw [Pi.add_apply, ← hx, Pi.sub_apply, add_sub_cancel]
    exact (h.add (memLp_jet (mBall0 n) (mBallD n))).ae_eq e
  have hmem : ∀ n, (hm n).toLp _ ∈ H1Space := fun n =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨fn n u', contDiff_fn n hUloc, hm n, rfl⟩)
  have hT : Tendsto (fun n => (hm n).toLp (smoothJet (fn n u'))) atTop
      (𝓝 (h.toLp (jet u G))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ n, ‖(hm n).toLp (smoothJet (fn n u')) - h.toLp (jet u G)‖ =
        (eLpNorm (smoothJet (fn n u') - jet u G) 2 ballMeasure).toReal := by
      intro n
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
    simp_rw [e]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    simpa [Function.comp_def] using this
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hT (Eventually.of_forall hmem)

end ConductivityDensity

namespace ConductivityDensity
open ConductivityClosure

/-! ## `WeakGradUnique` (reader C): weak gradients on the ball are unique a.e. -/

theorem memLp_fderiv_test {ψ : R3 → ℝ} (hψ : IsTest ψ) (v : R3) :
    MemLp (fun x => fderiv ℝ ψ x v) 2 ballMeasure :=
  (continuous_fderiv_apply_of_test hψ.1 v).memLp_of_hasCompactSupport
    ((hψ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℝ => L v) (by simp))

theorem weakGradUnique : WeakGradUnique := by
  intro u₀ u₁ G₀ G₁ W hu₀ hu₁ hG₀ hG₁ hW h₀ h₁ hd
  have comp : ∀ {G : R3 → R3}, MemLp G 2 ballMeasure → ∀ j : Fin 3,
      MemLp (fun x => G x j) 2 ballMeasure := fun hG j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp_memLp' hG
  have key : ∀ j : Fin 3, ∀ᵐ x ∂ballMeasure, W x j = G₀ x j - G₁ x j := by
    intro j
    set f : R3 → ℝ := fun x => W x j - (G₀ x j - G₁ x j) with hfdef
    have hf2 : MemLp f 2 ballMeasure := (comp hW j).sub ((comp hG₀ j).sub (comp hG₁ j))
    have hfi : IntegrableOn f ball volume := hf2.integrable (by norm_num)
    have hz := (Metric.isOpen_ball : IsOpen ball).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) hfi.locallyIntegrableOn ?_
    · have hz' : ∀ᵐ x ∂volume, x ∈ ball → f x = 0 := hz
      have hz'' : ∀ᵐ x ∂ballMeasure, f x = 0 := (ae_restrict_iff' mball).2 hz'
      filter_upwards [hz''] with x hx
      have := hx
      simp only [f] at this
      linarith
    · intro ψ hψc hψs hψt
      have hψ : IsTest ψ := ⟨hψc, hψs, hψt⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball)
        (fun x hx => by simp [test_zero_outside hψ hx])]
      have i1 : Integrable (fun x => u₀ x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) (volume.restrict ball) :=
        hu₀.integrable_mul (memLp_fderiv_test hψ _)
      have i2 : Integrable (fun x => u₁ x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) (volume.restrict ball) :=
        hu₁.integrable_mul (memLp_fderiv_test hψ _)
      have i3 : Integrable (fun x => G₀ x j * ψ x) (volume.restrict ball) :=
        (comp hG₀ j).integrable_mul (memLp_test hψ)
      have i4 : Integrable (fun x => G₁ x j * ψ x) (volume.restrict ball) :=
        (comp hG₁ j).integrable_mul (memLp_test hψ)
      have i5 : Integrable (fun x => W x j * ψ x) (volume.restrict ball) :=
        (comp hW j).integrable_mul (memLp_test hψ)
      have e0 := h₀ ψ hψ j
      have e1 := h₁ ψ hψ j
      have ed := hd ψ hψ j
      rw [show (fun x => (u₀ x - u₁ x) * fderiv ℝ ψ x (EuclideanSpace.single j 1)) =
          fun x => u₀ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) -
            u₁ x * fderiv ℝ ψ x (EuclideanSpace.single j 1) by funext x; ring,
        integral_sub i1 i2] at ed
      have hfun : (fun x => ψ x • f x) =
          fun x => (W x j * ψ x - G₀ x j * ψ x) + G₁ x j * ψ x := by
        funext x; simp only [f, smul_eq_mul]; ring
      have i53 : Integrable (fun x => W x j * ψ x - G₀ x j * ψ x) (volume.restrict ball) :=
        i5.sub i3
      rw [hfun, integral_add i53 i4, integral_sub i5 i3]
      linarith
  have hall : ∀ᵐ x ∂ballMeasure, ∀ j, W x j = G₀ x j - G₁ x j := ae_all_iff.2 key
  filter_upwards [hall] with x hx
  ext j
  simp [hx j]

theorem closure_C_reading_thm1_1 : type_of% @ReaderC.reading_thm1_1 :=
  ConductivityClosure.closure_C_reading_thm1_1 densityBridge weakGradUnique

end ConductivityDensity

namespace ConductivityDensity
open ConductivityClosure

/-! ## Readings of O125 closed with no density hypothesis -/

theorem closure_A_reading_thm_1_1 : type_of% @ReaderA.reading_thm_1_1 :=
  ConductivityClosure.closure_A_reading_thm_1_1 densityBridge

theorem closure_B_reading_thm11 : type_of% @ReaderB.reading_thm11 :=
  ConductivityClosure.closure_B_reading_thm11 densityBridge

theorem closure_B_reading_thm11_i : type_of% @ReaderB.reading_thm11_i :=
  ConductivityClosure.closure_B_reading_thm11_i densityBridge

theorem closure_B_reading_thm11_items : type_of% @ReaderB.reading_thm11_items :=
  ConductivityClosure.closure_B_reading_thm11_items densityBridge

end ConductivityDensity

#print axioms ConductivityDensity.densityBridge
#print axioms ConductivityDensity.closure_A_reading_thm_1_1
#print axioms ConductivityDensity.closure_B_reading_thm11
#print axioms ConductivityDensity.closure_B_reading_thm11_i
#print axioms ConductivityDensity.closure_B_reading_thm11_items
#print axioms DensityCore.tendsto_approx
#print axioms ConductivityDensity.weakGradUnique
#print axioms ConductivityDensity.closure_C_reading_thm1_1
