import Closure.ElasticityMollify2

/-!
# Translate-and-mollify approximation on `ℝ³` (run 2026-12-19T2227Z, O140 toward reader C's `reading_unique_solution`)

General tools, Mathlib only (no reader, no outside definition):

* `WG h w H`: `H` is the weak derivative of `h` along `w` on ALL of `ℝ³` (tested against every `C_c^∞(ℝ³)` function).
  Reader C's `HasWeakGrad Ω u G` is exactly `WG (Ω.indicator u_k) eᵢ (Ω.indicator G_{ki})` (`wg_of_indicator`).
* `T φ a h x = (φ ⋆ h)(x + a)`: mollify with the normed bump `φ`, then translate by `a`.
  It is smooth (`contDiff_T`), its derivative along `w` is `T φ a H` when `WG h w H` (`fderiv_T`),
  it vanishes wherever `h` vanishes on the ball of radius `rOut` around `x + a` (`T_eq_zero`),
  and `T (φ n) (a n) g → g` in `L²` when `rOut → 0` and `a n → 0` (`tendsto_T`: Mollify2's `tendsto_approx` plus
  continuity of translation in `L²`, Mathlib's `Lp.compMeasurePreserving_continuous`).
* `wg_mul`: the product rule `WG (χ h) w (χ H + (∂_w χ) h)` for smooth compactly supported `χ`.

These are the pieces of the density of `C_c^∞(Ω)` in the space of `H¹(ℝ³)` fields vanishing off a smooth
bounded `Ω` (translate each boundary piece of a partition of unity inward, then mollify).
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ENNReal Convolution

noncomputable section

set_option linter.unusedSectionVars false

namespace H10Density

open DensityCore2

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `H` is the weak derivative of `h` along `w` on all of `ℝ³`. -/
def WG (h : E3 → ℝ) (w : E3) (H : E3 → ℝ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, h x * fderiv ℝ φ x w = -∫ x, H x * φ x

/-- A weak-derivative identity over a measurable set `Ω`, tested against every `C_c^∞(ℝ³)` function, is the
global identity for the extensions by zero. -/
theorem wg_of_indicator {Ω : Set E3} (hΩ : MeasurableSet Ω) {u g : E3 → ℝ} {w : E3}
    (hw : ∀ ψ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in Ω, u x * fderiv ℝ ψ x w = -∫ x in Ω, g x * ψ x) :
    WG (Ω.indicator u) w (Ω.indicator g) := by
  intro ψ h1 h2
  have e1 : (fun x => Ω.indicator u x * fderiv ℝ ψ x w) = Ω.indicator (fun x => u x * fderiv ℝ ψ x w) := by
    funext x; by_cases hx : x ∈ Ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have e2 : (fun x => Ω.indicator g x * ψ x) = Ω.indicator (fun x => g x * ψ x) := by
    funext x; by_cases hx : x ∈ Ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [e1, e2, integral_indicator hΩ, integral_indicator hΩ]
  exact hw ψ h1 h2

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

/-- The derivative of a mollification is the mollification of the weak derivative, at every point. -/
theorem grad_conv {h H : E3 → ℝ} (hloc : LocallyIntegrable h volume) {w : E3} (hw : WG h w H) (y : E3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) y w =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] H) y := by
  rw [fderiv_conv_apply φ hloc, conv_swap]
  have key := hw _ (shift_contDiff φ y) (shift_compact φ y)
  simp_rw [fderiv_shift φ y] at key
  simp only [mul_neg, integral_neg, neg_inj] at key
  have e1 : (fun z => fderiv ℝ (φ.normed volume) (y - z) w * h z) =
      fun z => h z * fderiv ℝ (φ.normed volume) (y - z) w := by funext z; ring
  have e2 : (fun z => φ.normed volume (y - z) * H z) = fun z => H z * φ.normed volume (y - z) := by
    funext z; ring
  rw [e1, e2]
  exact key

/-- Translate-then-mollify: `T φ a h x = (φ ⋆ h)(x + a)`. -/
def T (a : E3) (h : E3 → ℝ) : E3 → ℝ := fun x => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) (x + a)

theorem contDiff_conv {h : E3 → ℝ} (hloc : LocallyIntegrable h volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) :=
  (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hloc

theorem contDiff_T (a : E3) {h : E3 → ℝ} (hloc : LocallyIntegrable h volume) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (T φ a h) :=
  (contDiff_conv φ hloc).comp (contDiff_id.add contDiff_const)

theorem fderiv_T (a : E3) {h H : E3 → ℝ} (hloc : LocallyIntegrable h volume) {w : E3} (hw : WG h w H)
    (x : E3) : fderiv ℝ (T φ a h) x w = T φ a H x := by
  have e : T φ a h = fun y => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) (y + a) := rfl
  rw [e, fderiv_comp_add_right]
  rw [grad_conv φ hloc hw (x + a)]
  rfl

/-- `T φ a h x = 0` when `h` vanishes on the open ball of radius `rOut` around `x + a`. -/
theorem T_eq_zero (a : E3) {h : E3 → ℝ} {x : E3} (hx : ∀ z, dist z (x + a) < φ.rOut → h z = 0) :
    T φ a h x = 0 := by
  unfold T
  rw [conv_swap]
  have : (fun z => φ.normed volume (x + a - z) * h z) = fun _ => (0 : ℝ) := by
    funext z
    by_cases hz : dist z (x + a) < φ.rOut
    · rw [hx z hz, mul_zero]
    · have : φ.normed volume (x + a - z) = 0 := by
        apply Function.notMem_support.1
        rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
        exact hz
      rw [this, zero_mul]
  rw [this, integral_zero]

end Bump

/-! ## `L²` convergence of translate-then-mollify -/

/-- The translation `x ↦ x + a` as a continuous map. -/
def trans (a : E3) : C(E3, E3) := ⟨fun x => x + a, continuous_id.add continuous_const⟩

theorem tendsto_trans {a : ℕ → E3} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => trans (a n)) atTop (𝓝 (trans 0)) := by
  let F : C(E3 × E3, E3) := ⟨fun p => p.2 + p.1, continuous_snd.add continuous_fst⟩
  have hc : Continuous fun b : E3 => F.curry b := F.curry.continuous
  have e : ∀ b, F.curry b = trans b := fun b => by ext x; simp [F, trans]
  have := (hc.tendsto 0).comp ha
  simp only [e] at this
  exact this

theorem mp_trans (a : E3) : MeasurePreserving (trans a) volume volume :=
  measurePreserving_add_right volume a

/-- Translation is continuous in `L²`. -/
theorem tendsto_translate {a : ℕ → E3} (ha : Tendsto a atTop (𝓝 0)) {g : E3 → ℝ} (hg2 : MemLp g 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => g (x + a n) - g x) 2 volume) atTop (𝓝 0) := by
  have hT := (tendsto_const_nhds (x := hg2.toLp g)).compMeasurePreservingLp (tendsto_trans ha)
    (fun n => mp_trans (a n)) (mp_trans 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h0 : Lp.compMeasurePreserving (trans 0) (mp_trans 0) (hg2.toLp g) = hg2.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hg2.toLp g) (mp_trans 0)] with x hx
    rw [hx]
    simp [trans]
  rw [h0, Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hT
  refine hT.congr (fun n => eLpNorm_congr_ae ?_)
  have h1 := Lp.coeFn_compMeasurePreserving (hg2.toLp g) (mp_trans (a n))
  have h2 := hg2.coeFn_toLp
  have h3 : (fun x => hg2.toLp g (x + a n)) =ᵐ[volume] fun x => g (x + a n) :=
    (mp_trans (a n)).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  simp only [Pi.sub_apply, e1, Function.comp_apply, e2]
  exact congrArg (· - g x) (by simpa [trans] using e3)

/-- **Translate-then-mollify approximation in `L²`.** -/
theorem tendsto_T (φ : ℕ → ContDiffBump (0 : E3)) (a : ℕ → E3)
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    {g : E3 → ℝ} (hg : StronglyMeasurable g) (hg2 : MemLp g 2 volume) :
    Tendsto (fun n => eLpNorm (T (φ n) (a n) g - g) 2 volume) atTop (𝓝 0) := by
  have hA := tendsto_approx volume φ (fun _ => 1) (fun _ => 1) hφ
    (fun _ => ⟨by norm_num, by norm_num⟩) tendsto_const_nhds (fun _ => by norm_num) tendsto_const_nhds hg hg2
  have hB := tendsto_translate ha hg2
  have hloc : LocallyIntegrable g volume := hg2.locallyIntegrable (by norm_num)
  have hsplit : ∀ n, T (φ n) (a n) g - g =
      (fun x => (approxOp volume 1 1 (φ n) g - g) (x + a n)) + (fun x => g (x + a n) - g x) := by
    intro n; funext x; simp [T, approxOp]
  have hm1 : ∀ n, AEStronglyMeasurable (approxOp volume 1 1 (φ n) g - g) volume := fun n =>
    ((continuous_approxOp volume _ _ _ hloc).aestronglyMeasurable).sub hg.aestronglyMeasurable
  have heq : ∀ n, eLpNorm (fun x => (approxOp volume 1 1 (φ n) g - g) (x + a n)) 2 volume =
      eLpNorm (approxOp volume 1 1 (φ n) g - g) 2 volume := fun n =>
    eLpNorm_comp_measurePreserving (hm1 n) (mp_trans (a n))
  have hm2 : ∀ n, AEStronglyMeasurable (fun x => (approxOp volume 1 1 (φ n) g - g) (x + a n)) volume :=
    fun n => (hm1 n).comp_measurePreserving (mp_trans (a n))
  have hm3 : ∀ n, AEStronglyMeasurable (fun x => g (x + a n) - g x) volume := fun n =>
    (hg.aestronglyMeasurable.comp_measurePreserving (mp_trans (a n))).sub hg.aestronglyMeasurable
  have hsum : Tendsto (fun n => eLpNorm (approxOp volume 1 1 (φ n) g - g) 2 volume +
      eLpNorm (fun x => g (x + a n) - g x) 2 volume) atTop (𝓝 0) := by
    simpa using hA.add hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) (fun n => ?_)
  rw [hsplit n, ← heq n]
  first
  | exact eLpNorm_add_le (hm2 n) (hm3 n) (by norm_num)
  | exact eLpNorm_add_le (by norm_num)

/-! ## The product rule for global weak derivatives -/

theorem wg_mul {h H : E3 → ℝ} (hloc : LocallyIntegrable h volume) (hHloc : LocallyIntegrable H volume)
    {w : E3} (hw : WG h w H) {χ : E3 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    WG (fun x => χ x * h x) w (fun x => χ x * H x + fderiv ℝ χ x w * h x) := by
  intro ψ hψ hψc
  have hd1 : Differentiable ℝ χ := hχ.differentiable (by first | exact le_top | simp)
  have hd2 : Differentiable ℝ ψ := hψ.differentiable (by first | exact le_top | simp)
  have hprod : ∀ x, fderiv ℝ (fun y => χ y * ψ y) x w = χ x * fderiv ℝ ψ x w + ψ x * fderiv ℝ χ x w := by
    intro x
    rw [fderiv_fun_mul (hd1 x) (hd2 x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have key := hw (fun y => χ y * ψ y) (hχ.mul hψ) (hχc.mul_right)
  simp_rw [hprod] at key
  -- integrability of the pieces
  have c1 : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
  have c2 : Continuous fun x => fderiv ℝ χ x w :=
    (hχ.continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
  have k1 : HasCompactSupport fun x => χ x * fderiv ℝ ψ x w := hχc.mul_right
  have k2 : HasCompactSupport fun x => ψ x * fderiv ℝ χ x w := hψc.mul_right
  have k3 : HasCompactSupport fun x => χ x * ψ x := hχc.mul_right
  have i1 : Integrable (fun x => h x * (χ x * fderiv ℝ ψ x w)) volume :=
    hloc.integrable_smul_right_of_hasCompactSupport (hχ.continuous.mul c1) k1 |>.congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul])
  have i2 : Integrable (fun x => h x * (ψ x * fderiv ℝ χ x w)) volume :=
    hloc.integrable_smul_right_of_hasCompactSupport (hψ.continuous.mul c2) k2 |>.congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul])
  have i3 : Integrable (fun x => H x * (χ x * ψ x)) volume :=
    hHloc.integrable_smul_right_of_hasCompactSupport (hχ.continuous.mul hψ.continuous) k3 |>.congr
      (Eventually.of_forall fun x => by simp [smul_eq_mul])
  have e1 : (fun x => h x * (χ x * fderiv ℝ ψ x w + ψ x * fderiv ℝ χ x w)) =
      fun x => h x * (χ x * fderiv ℝ ψ x w) + h x * (ψ x * fderiv ℝ χ x w) := by funext x; ring
  rw [e1, integral_add i1 i2] at key
  have e2 : (fun x => χ x * h x * fderiv ℝ ψ x w) = fun x => h x * (χ x * fderiv ℝ ψ x w) := by
    funext x; ring
  have e3 : (fun x => (χ x * H x + fderiv ℝ χ x w * h x) * ψ x) =
      fun x => H x * (χ x * ψ x) + h x * (ψ x * fderiv ℝ χ x w) := by funext x; ring
  rw [e2, e3, integral_add i3 i2]
  linarith

end H10Density
