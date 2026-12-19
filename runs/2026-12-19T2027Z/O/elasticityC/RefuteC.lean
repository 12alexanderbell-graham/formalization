import Readings.elasticity
import Closure.ElasticityMollify2

/-!
# O140 (target O): reader C's main and abstract readings refuted in Lean (run 2026-12-19T2027Z)

Reader C's `HasWeakGrad` tests the weak-derivative identity against every `φ ∈ C_c^∞(ℝ³)`, with no
`tsupport φ ⊆ Ω` (adjudication `runs/2026-12-12T0628Z/adjudication/O140.md`: REFUTED-TEXT, argued, not
formalized). This module proves the consequence in Lean, on the unit ball `B1`:

1. `density`: every `v` with `HasWeakGrad B1 v Gv` is the `H¹`-limit (gradients in `L²(B1)`) of test fields
   (`TestVec B1`): `φ_n = (ρ_n ⋆ ṽ)(t_n x)` with `t_n = 1 + 2 r_n > 1` (a dilation that SHRINKS the support) and a
   bump of radius `r_n`; because C's identity holds for every test function on `ℝ³`, the derivative of the
   mollification is the mollification of `G̃` everywhere, and `DensityCore2.tendsto_approx` gives `L²` convergence.
2. `vanish`: for constant moduli, a weak solution `u` of C's sense has `∫_{B1} bil(∇u, Gv) = 0` for EVERY `v` in
   C's `H1` (pass to the limit in the weak equation, Cauchy–Schwarz).
3. Hence `DNRel B1 c c f g r ↔ (∃ weak solution with trace f) ∧ r = 0` for every `g` in C's `TraceSpace`, and
   weak solutions for `(2, 2)` and `(1, 1)` coincide, so C's hypothesis `hΛ` holds for the admissible pairs
   `(λ, μ) = (1, 1)` and `(2, 2)`, which differ at `0 ∈ B1`.

`refute_C_main : ¬ type_of% @ReaderC.reading_main`, `refute_C_abstract : ¬ type_of% @ReaderC.reading_abstract`.
Nothing about OpenAI's frozen statement or the paper is used: this shows only that C's two readings are false
statements (so they cannot be closed, and the adjudication's REFUTED-TEXT now rests on a Lean fact).
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ENNReal Convolution

noncomputable section

set_option linter.unusedSectionVars false

namespace ElasticityRefuteC

open ReaderC DensityCore2

/-- The unit ball of `ℝ³`. -/
abbrev B1 : Set E3 := Metric.ball (0 : E3) 1

theorem mB1 : MeasurableSet B1 := measurableSet_ball

/-! ## The unit ball is a `SmoothBdd` domain; constant moduli are admissible -/

theorem smoothBdd_ball : SmoothBdd B1 := by
  refine ⟨isOpen_ball, isBounded_ball, (convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩, ?_⟩
  intro p hp
  have hp1 : ‖p‖ = 1 := by
    rw [frontier_ball (0 : E3) one_ne_zero, mem_sphere_zero_iff_norm] at hp
    exact hp
  refine ⟨Metric.ball p (1 / 2), ball_mem_nhds p (by norm_num), fun x => ‖x‖ ^ 2 - 1, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq ℝ).sub contDiff_const
  · intro x hx
    have hxn : 1 / 2 ≤ ‖x‖ := by
      rw [mem_ball, dist_eq_norm] at hx
      have := norm_sub_norm_le p x
      rw [← norm_neg, neg_sub] at hx
      linarith
    have hd : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv]
    intro h0
    have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L x) h0
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
    nlinarith [sq_nonneg ‖x‖]
  · intro x _
    rw [mem_ball, dist_zero_right]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]

theorem adm_const (c : ℝ) (hc : 0 < c) (Ω : Set E3) : Admissible Ω (fun _ => c) (fun _ => c) :=
  ⟨⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩, ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩,
    fun _ _ => hc, fun _ _ => by linarith⟩

/-! ## Radii and dilation factors -/

def rS (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

/-- `t_n > 1`: `x ↦ h (t_n x)` shrinks the support of `h` by the factor `t_n`. -/
def tS (n : ℕ) : ℝ := 1 + 2 * rS n

theorem rS_pos (n : ℕ) : 0 < rS n := by unfold rS; positivity

theorem rS_le (n : ℕ) : rS n ≤ 1 / 4 := by
  unfold rS
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tS_pos (n : ℕ) : 0 < tS n := by unfold tS; linarith [rS_pos n]

theorem tendsto_rS : Tendsto rS atTop (𝓝 0) := by
  unfold rS
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem tendsto_tS : Tendsto tS atTop (𝓝 1) := by
  have e : tS = fun n => 1 + 2 * rS n := rfl
  rw [e]
  simpa using (tendsto_rS.const_mul 2).const_add 1

theorem tS_mem (n : ℕ) : tS n ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have := rS_pos n
  have := rS_le n
  unfold tS
  constructor <;> linarith

theorem abs_tS_le (n : ℕ) : |tS n| ≤ 2 := by
  rw [abs_of_pos (tS_pos n)]
  have := rS_le n
  unfold tS
  linarith

theorem rad_lt (n : ℕ) : (1 + rS n) / tS n < 1 := by
  rw [div_lt_one (tS_pos n)]
  unfold tS
  linarith [rS_pos n]

def bump (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := rS n / 2
  rOut := rS n
  rIn_pos := by have := rS_pos n; positivity
  rIn_lt_rOut := by have := rS_pos n; linarith

/-! ## Convolution with a bump: the derivative moves onto `u` through C's identity -/

section Bump

variable (φ : ContDiffBump (0 : E3))

theorem conv_swap (h : E3 → ℝ) (y : E3) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) y = ∫ z, φ.normed volume (y - z) * h z := by
  rw [convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul]

theorem fderiv_conv_apply {h : E3 → ℝ} (hh : LocallyIntegrable h volume) (y v : E3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) y v =
      ∫ z, fderiv ℝ (φ.normed volume) (y - z) v * h z := by
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hd := (φ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    hc1 hh y
  rw [hd.fderiv, convolution_def]
  have hint := ((φ.hasCompactSupport_normed (μ := volume)).fderiv (𝕜 := ℝ)).convolutionExists_left
    (precompL E3 (lsmul ℝ ℝ)) (hc1.continuous_fderiv (by first | exact le_rfl | exact one_ne_zero)) hh y
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [precompL_apply, lsmul_apply, smul_eq_mul]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_cancel]

theorem shift_contDiff (y : E3) : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ.normed volume (y - z)) :=
  φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)

theorem shift_compact (y : E3) : HasCompactSupport (fun z => φ.normed volume (y - z)) := by
  have hsupp : Function.support (fun z => φ.normed volume (y - z)) ⊆ Metric.closedBall y φ.rOut := by
    intro z hz
    have : y - z ∈ Function.support (φ.normed volume) := hz
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
    exact this.le
  exact HasCompactSupport.intro (isCompact_closedBall y φ.rOut)
    (fun z hz => Function.notMem_support.1 (fun h => hz (hsupp h)))

theorem fderiv_shift (y z v : E3) :
    fderiv ℝ (fun z => φ.normed volume (y - z)) z v = -(fderiv ℝ (φ.normed volume) (y - z) v) := by
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hd : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (y - z)) (y - z) :=
    ((hc1.differentiable (by first | exact le_rfl | exact one_ne_zero)) (y - z)).hasFDerivAt
  have := hd.comp z ((hasFDerivAt_id z).const_sub y)
  rw [show (fun z => φ.normed volume (y - z)) = φ.normed volume ∘ HSub.hSub y from rfl,
    this.fderiv]
  simp

/-- C's identity holds for every test function on `ℝ³`, so at EVERY point `y` the derivative of the
mollified extension by zero is the mollified extension of the weak derivative. -/
theorem grad_conv {u g : E3 → ℝ} (hloc : LocallyIntegrable (B1.indicator u) volume) (i : Fin 3)
    (hw : ∀ ψ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in B1, u x * partialD i ψ x = -∫ x in B1, g x * ψ x) (y : E3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] B1.indicator u) y (EuclideanSpace.single i 1) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] B1.indicator g) y := by
  rw [fderiv_conv_apply φ hloc, conv_swap]
  have key := hw _ (shift_contDiff φ y) (shift_compact φ y)
  unfold partialD at key
  simp_rw [fderiv_shift φ y] at key
  simp only [mul_neg, integral_neg, neg_inj] at key
  have e1 : (fun z => fderiv ℝ (φ.normed volume) (y - z) (EuclideanSpace.single i 1) *
      B1.indicator u z) = B1.indicator (fun z => u z *
        fderiv ℝ (φ.normed volume) (y - z) (EuclideanSpace.single i 1)) := by
    funext z
    by_cases hz : z ∈ B1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, mul_comm]
  have e2 : (fun z => φ.normed volume (y - z) * B1.indicator g z) =
      B1.indicator (fun z => g z * φ.normed volume (y - z)) := by
    funext z
    by_cases hz : z ∈ B1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, mul_comm]
  rw [e1, e2, integral_indicator mB1, integral_indicator mB1]
  exact key

end Bump

/-! ## The approximants -/

def conv (n : ℕ) (h : E3 → ℝ) : E3 → ℝ := (bump n).normed volume ⋆[lsmul ℝ ℝ, volume] h

/-- `f_n(x) = (ρ_n ⋆ ũ)(t_n x)`. -/
def fn (n : ℕ) (u : E3 → ℝ) : E3 → ℝ := fun x => conv n (B1.indicator u) (tS n • x)

theorem contDiff_conv (n : ℕ) {h : E3 → ℝ} (hloc : LocallyIntegrable h volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (conv n h) :=
  ((bump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    (bump n).contDiff_normed hloc

theorem contDiff_fn (n : ℕ) {u : E3 → ℝ} (hloc : LocallyIntegrable (B1.indicator u) volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fn n u) :=
  (contDiff_conv n hloc).comp (contDiff_const_smul (tS n))

theorem partialD_fn (n : ℕ) {u g : E3 → ℝ} (hloc : LocallyIntegrable (B1.indicator u) volume)
    (i : Fin 3)
    (hw : ∀ ψ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in B1, u x * partialD i ψ x = -∫ x in B1, g x * ψ x) (x : E3) :
    partialD i (fn n u) x = approxOp volume (tS n) (tS n) (bump n) (B1.indicator g) x := by
  have hC : Differentiable ℝ (conv n (B1.indicator u)) :=
    (contDiff_conv n hloc).differentiable (by first | exact le_top | simp)
  have hd := (hC (tS n • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (tS n))
  have e : fn n u = conv n (B1.indicator u) ∘ HSMul.hSMul (tS n) := rfl
  rw [partialD, e, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [conv, grad_conv (bump n) hloc i hw (tS n • x)]
  simp [approxOp]

theorem fn_zero (n : ℕ) (u : E3 → ℝ) {x : E3} (hx : (1 + rS n) / tS n ≤ ‖x‖) : fn n u x = 0 := by
  unfold fn conv
  apply conv_eq_zero_of_norm_ge volume (bump n) (R := 1) (g := B1.indicator u)
  · intro z hz
    apply Set.indicator_of_notMem
    rw [mem_ball, dist_zero_right]
    linarith
  · show 1 + rS n ≤ ‖tS n • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tS_pos n)]
    rw [div_le_iff₀ (tS_pos n)] at hx
    linarith

theorem support_fn (n : ℕ) (u : E3 → ℝ) :
    Function.support (fn n u) ⊆ Metric.closedBall 0 ((1 + rS n) / tS n) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hx (fn_zero n u h.le)

theorem hasCompactSupport_fn (n : ℕ) (u : E3 → ℝ) : HasCompactSupport (fn n u) :=
  HasCompactSupport.intro (isCompact_closedBall _ _)
    (fun x hx => Function.notMem_support.1 (fun h => hx (support_fn n u h)))

theorem tsupport_fn (n : ℕ) (u : E3 → ℝ) : tsupport (fn n u) ⊆ B1 :=
  (closure_minimal (support_fn n u) isClosed_closedBall).trans (closedBall_subset_ball (rad_lt n))

/-! ## Density of test fields in C's `H1` on the unit ball -/

theorem density {v : VecField} {Gv : Fin 3 → Fin 3 → E3 → ℝ} (hv : HasWeakGrad B1 v Gv) :
    ∃ φ : ℕ → VecField, (∀ n, TestVec B1 (φ n)) ∧ ∀ k i,
      Tendsto (fun n => eLpNorm (fun x => partialD i (φ n k) x - Gv k i x) 2 (volume.restrict B1))
        atTop (𝓝 0) := by
  obtain ⟨hv2, hG2, hw⟩ := hv
  set v' : VecField := fun k => (hv2 k).aestronglyMeasurable.mk (v k) with hv'def
  set G' : Fin 3 → Fin 3 → E3 → ℝ := fun k i => (hG2 k i).aestronglyMeasurable.mk (Gv k i)
    with hG'def
  have hG'm : ∀ k i, StronglyMeasurable (G' k i) := fun k i =>
    (hG2 k i).aestronglyMeasurable.stronglyMeasurable_mk
  have hve : ∀ k, v k =ᵐ[volume.restrict B1] v' k := fun k => (hv2 k).aestronglyMeasurable.ae_eq_mk
  have hGe : ∀ k i, Gv k i =ᵐ[volume.restrict B1] G' k i := fun k i =>
    (hG2 k i).aestronglyMeasurable.ae_eq_mk
  have hv'2 : ∀ k, MemLp (v' k) 2 (volume.restrict B1) := fun k => (hv2 k).ae_eq (hve k)
  have hG'2 : ∀ k i, MemLp (G' k i) 2 (volume.restrict B1) := fun k i => (hG2 k i).ae_eq (hGe k i)
  have hw' : ∀ k i (ψ : E3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in B1, v' k x * partialD i ψ x = -∫ x in B1, G' k i x * ψ x := by
    intro k i ψ h1 h2
    have e1 : ∫ x in B1, v' k x * partialD i ψ x = ∫ x in B1, v k x * partialD i ψ x :=
      integral_congr_ae (by filter_upwards [hve k] with x hx; rw [hx])
    have e2 : ∫ x in B1, G' k i x * ψ x = ∫ x in B1, Gv k i x * ψ x :=
      integral_congr_ae (by filter_upwards [hGe k i] with x hx; rw [hx])
    rw [e1, e2]
    exact hw k i ψ h1 h2
  have hU2 : ∀ k, MemLp (B1.indicator (v' k)) 2 volume := fun k => by
    first
    | exact (memLp_indicator_iff_restrict mB1.nullMeasurableSet).2 (hv'2 k)
    | exact (memLp_indicator_iff_restrict mB1).2 (hv'2 k)
  have hGj2 : ∀ k i, MemLp (B1.indicator (G' k i)) 2 volume := fun k i => by
    first
    | exact (memLp_indicator_iff_restrict mB1.nullMeasurableSet).2 (hG'2 k i)
    | exact (memLp_indicator_iff_restrict mB1).2 (hG'2 k i)
  have hUloc : ∀ k, LocallyIntegrable (B1.indicator (v' k)) volume := fun k =>
    (hU2 k).locallyIntegrable (by norm_num)
  refine ⟨fun n k => fn n (v' k), fun n k => ⟨contDiff_fn n (hUloc k), hasCompactSupport_fn n _,
    tsupport_fn n _⟩, ?_⟩
  intro k i
  have hr : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := tendsto_rS
  have T := tendsto_approx volume bump tS tS hr tS_mem tendsto_tS abs_tS_le tendsto_tS
    ((hG'm k i).indicator mB1) (hGj2 k i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun _ => by simp)
    (fun n => ?_)
  have hae : (fun x => partialD i (fn n (v' k)) x - Gv k i x) =ᵐ[volume.restrict B1]
      (approxOp volume (tS n) (tS n) (bump n) (B1.indicator (G' k i)) - B1.indicator (G' k i)) := by
    filter_upwards [hGe k i, ae_restrict_mem mB1] with x hx hxB
    rw [partialD_fn n (hUloc k) i (hw' k i) x, hx, Pi.sub_apply, Set.indicator_of_mem hxB]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ## Passing to the limit in the weak equation -/

/-- `|∫ f g| ≤ ‖f‖₂ ‖g‖₂` (as in `runs/2026-12-17T1827Z/O/conductivity/GlueA.lean`). -/
theorem abs_integral_mul_le {μ : Measure E3} {f g : E3 → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := abs_real_inner_le_norm hf.toLp hg.toLp
  have e : inner ℝ hf.toLp hg.toLp = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  rw [e, Lp.norm_toLp, Lp.norm_toLp] at h
  exact h

theorem tendsto_integral_mul {μ : Measure E3} {S : E3 → ℝ} (hS : MemLp S 2 μ)
    {a : ℕ → E3 → ℝ} {b : E3 → ℝ} (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => a n x - b x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, S x * a n x ∂μ) atTop (𝓝 (∫ x, S x * b x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : ∀ n, MemLp (fun x => a n x - b x) 2 μ := fun n => (ha n).sub hb
  have e : ∀ n, ∫ x, S x * a n x ∂μ - ∫ x, S x * b x ∂μ = ∫ x, S x * (a n x - b x) ∂μ := by
    intro n
    have i1 : Integrable (fun x => S x * a n x) μ := hS.integrable_mul (ha n)
    have i2 : Integrable (fun x => S x * b x) μ := hS.integrable_mul hb
    rw [← integral_sub i1 i2]
    congr 1
    funext x
    ring
  apply squeeze_zero (g := fun n => (eLpNorm S 2 μ).toReal * (eLpNorm (fun x => a n x - b x) 2 μ).toReal)
  · exact fun n => norm_nonneg _
  · intro n
    rw [e n, Real.norm_eq_abs]
    exact abs_integral_mul_le hS (hd n)
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa using this.const_mul (eLpNorm S 2 μ).toReal

/-- The stress of constant moduli `λ = μ = c`, so that `bil c c G H = Σ_{k,i} S_{ki} H_{ki}`. -/
def Sf (c : ℝ) (G : Fin 3 → Fin 3 → E3 → ℝ) (k i : Fin 3) (x : E3) : ℝ :=
  (if k = i then c else 0) * divG G x + c * (G k i x + G i k x)

theorem bil_eq (c : ℝ) (G H : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) :
    bil (fun _ => c) (fun _ => c) G H x = ∑ k, ∑ i, Sf c G k i x * H k i x := by
  simp [bil, divG, strainG, Sf, Fin.sum_univ_three]
  ring

theorem memLp_Sf {μ : Measure E3} (c : ℝ) {G : Fin 3 → Fin 3 → E3 → ℝ}
    (hG : ∀ k i, MemLp (G k i) 2 μ) (k i : Fin 3) : MemLp (Sf c G k i) 2 μ := by
  have hdiv : MemLp (divG G) 2 μ := by
    have : divG G = fun x => G 0 0 x + G 1 1 x + G 2 2 x := by
      funext x; simp [divG, Fin.sum_univ_three]
    rw [this]
    exact ((hG 0 0).add (hG 1 1)).add (hG 2 2)
  exact (hdiv.const_mul _).add (((hG k i).add (hG i k)).const_mul c)

theorem integral_bil {c : ℝ} {G H : Fin 3 → Fin 3 → E3 → ℝ}
    (hG : ∀ k i, MemLp (G k i) 2 (volume.restrict B1))
    (hH : ∀ k i, MemLp (H k i) 2 (volume.restrict B1)) :
    ∫ x in B1, bil (fun _ => c) (fun _ => c) G H x =
      ∑ k, ∑ i, ∫ x in B1, Sf c G k i x * H k i x := by
  simp_rw [bil_eq]
  have hi : ∀ k i, Integrable (fun x => Sf c G k i x * H k i x) (volume.restrict B1) :=
    fun k i => (memLp_Sf c hG k i).integrable_mul (hH k i)
  calc ∫ x in B1, ∑ k, ∑ i, Sf c G k i x * H k i x
      = ∑ k, ∫ x in B1, ∑ i, Sf c G k i x * H k i x :=
        integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun i _ => hi k i))
    _ = _ := Finset.sum_congr rfl (fun k _ => integral_finset_sum _ (fun i _ => hi k i))

theorem memLp_partialD_test {φ : VecField} (hφ : TestVec B1 φ) (k i : Fin 3) :
    MemLp (fun x => partialD i (φ k) x) 2 (volume.restrict B1) := by
  obtain ⟨h1, h2, _⟩ := hφ k
  have hc : Continuous (fun x => fderiv ℝ (φ k) x) :=
    h1.continuous_fderiv (by first | exact le_top | simp | decide)
  have hcont : Continuous (fun x => partialD i (φ k) x) := by
    unfold partialD
    exact hc.clm_apply continuous_const
  have hsupp : HasCompactSupport (fun x => partialD i (φ k) x) := by
    refine (h2.fderiv (𝕜 := ℝ)).mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [partialD, h0]
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict B1

/-- **C's weak solutions are orthogonal to all of C's `H1`** (constant moduli, unit ball). -/
theorem vanish {c : ℝ} {u : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ}
    (hu : IsWeakSol B1 (fun _ => c) (fun _ => c) u G)
    {v : VecField} {Gv : Fin 3 → Fin 3 → E3 → ℝ} (hv : HasWeakGrad B1 v Gv) :
    ∫ x in B1, bil (fun _ => c) (fun _ => c) G Gv x = 0 := by
  obtain ⟨φ, hφT, hφc⟩ := density hv
  have hG2 := hu.1.2.1
  have hGv2 := hv.2.1
  have hgrad : ∀ n k i, MemLp (fun x => partialD i (φ n k) x) 2 (volume.restrict B1) :=
    fun n k i => memLp_partialD_test (hφT n) k i
  have h0 : ∀ n, ∫ x in B1, bil (fun _ => c) (fun _ => c) G (gradOf (φ n)) x = 0 :=
    fun n => hu.2 (φ n) (hφT n)
  have hlim : Tendsto (fun n => ∫ x in B1, bil (fun _ => c) (fun _ => c) G (gradOf (φ n)) x) atTop
      (𝓝 (∫ x in B1, bil (fun _ => c) (fun _ => c) G Gv x)) := by
    have e : (fun n => ∫ x in B1, bil (fun _ => c) (fun _ => c) G (gradOf (φ n)) x) =
        fun n => ∑ k, ∑ i, ∫ x in B1, Sf c G k i x * partialD i (φ n k) x := by
      funext n
      exact integral_bil hG2 (fun k i => hgrad n k i)
    rw [e, integral_bil hG2 hGv2]
    refine tendsto_finset_sum _ (fun k _ => tendsto_finset_sum _ (fun i _ => ?_))
    exact tendsto_integral_mul (memLp_Sf c hG2 k i) (fun n => hgrad n k i) (hGv2 k i) (hφc k i)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (h0 n).symm))

/-! ## C's displacement-to-traction relation cannot see the moduli -/

theorem dnrel_iff {c : ℝ} {f g : E3 → Fin 3 → ℝ} (hg : g ∈ TraceSpace B1) (r : ℝ) :
    DNRel B1 (fun _ => c) (fun _ => c) f g r ↔
      (∃ u G, IsWeakSol B1 (fun _ => c) (fun _ => c) u G ∧ IsTrace B1 u G f) ∧ r = 0 := by
  constructor
  · rintro ⟨u, G, hu, hf, hall⟩
    obtain ⟨v, Gv, hv, hvg⟩ := hg
    exact ⟨⟨u, G, hu, hf⟩, (hall v Gv hv hvg).trans (vanish hu hv)⟩
  · rintro ⟨⟨u, G, hu, hf⟩, rfl⟩
    exact ⟨u, G, hu, hf, fun v Gv hv _ => (vanish hu hv).symm⟩

theorem bil_scale (G H : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) :
    bil (fun _ => (2 : ℝ)) (fun _ => 2) G H x = 2 * bil (fun _ => (1 : ℝ)) (fun _ => 1) G H x := by
  simp only [bil]
  ring

theorem weakSol_iff {u : VecField} {G : Fin 3 → Fin 3 → E3 → ℝ} :
    IsWeakSol B1 (fun _ => (2 : ℝ)) (fun _ => 2) u G ↔
      IsWeakSol B1 (fun _ => (1 : ℝ)) (fun _ => 1) u G := by
  unfold IsWeakSol
  simp_rw [bil_scale, integral_const_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ hφ => by have := h2 φ hφ; linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ hφ => by have := h2 φ hφ; linarith⟩

/-- C's hypothesis `hΛ` holds for the admissible pairs `(1, 1)` and `(2, 2)` on the unit ball. -/
theorem hΛ_C : ∀ f ∈ TraceSpace B1, ∀ g ∈ TraceSpace B1, ∀ r : ℝ,
    DNRel B1 (fun _ => (1 : ℝ)) (fun _ => 1) f g r ↔ DNRel B1 (fun _ => (2 : ℝ)) (fun _ => 2) f g r := by
  intro f _ g hg r
  rw [dnrel_iff hg, dnrel_iff hg]
  simp only [weakSol_iff]

/-- **Reader C's `reading_main` is false.** -/
theorem refute_C_main : ¬ type_of% @ReaderC.reading_main := by
  intro h
  have := h B1 smoothBdd_ball (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 2)
    (adm_const 1 one_pos B1) (adm_const 2 two_pos B1) hΛ_C 0 (mem_ball_self one_pos)
  norm_num at this

/-- **Reader C's `reading_abstract` is false.** -/
theorem refute_C_abstract : ¬ type_of% @ReaderC.reading_abstract := by
  intro h
  have := h B1 smoothBdd_ball (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 2)
    (adm_const 1 one_pos B1) (adm_const 2 two_pos B1) hΛ_C 0 (mem_ball_self one_pos)
  norm_num at this

end ElasticityRefuteC

#print axioms ElasticityRefuteC.refute_C_main
#print axioms ElasticityRefuteC.refute_C_abstract
