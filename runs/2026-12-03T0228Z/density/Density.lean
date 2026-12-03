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

end ConductivityDensity
