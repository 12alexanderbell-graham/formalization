-- Copied from runs/2026-12-03T0228Z/density/Mollify.lean (namespace DensityCore) by run 2026-12-19T2027Z, with the
-- dilation factor allowed in [1/2, 2] and the multiplier in [-2, 2] (DensityCore2), so that dilations x ↦ h (t x) with t > 1
-- (which shrink supports) are covered.
import Mathlib

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ENNReal Convolution

noncomputable section

set_option linter.unusedSectionVars false

namespace DensityCore2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The probability measure with density `φ.normed μ`. -/
def bumpMeasure (φ : ContDiffBump (0 : V)) : Measure V :=
  μ.withDensity (fun s => ENNReal.ofReal (φ.normed μ s))

instance (φ : ContDiffBump (0 : V)) : IsProbabilityMeasure (bumpMeasure μ φ) := by
  constructor
  rw [bumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed)
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

theorem enorm_conv_le (φ : ContDiffBump (0 : V)) (h : V → E) (x : V) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ≤ ∫⁻ s, ‖h (x - s)‖ₑ ∂(bumpMeasure μ φ) := by
  rw [convolution_def]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  rw [bumpMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    φ.continuous_normed.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  simp only [lsmul_apply, Pi.mul_apply, enorm_smul]
  rw [Real.enorm_eq_ofReal (φ.nonneg_normed s)]

theorem enorm_conv_sq_le (φ : ContDiffBump (0 : V)) {h : V → E} (hh : StronglyMeasurable h)
    (x : V) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ s, ‖h (x - s)‖ₑ ^ (2 : ℝ) ∂(bumpMeasure μ φ) := by
  have hm : AEStronglyMeasurable (fun s => h (x - s)) (bumpMeasure μ φ) :=
    (hh.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable
  have h1 : ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ≤
      eLpNorm' (fun s => h (x - s)) 2 (bumpMeasure μ φ) := by
    refine (enorm_conv_le μ φ h x).trans ?_
    have := eLpNorm'_le_eLpNorm'_of_exponent_le (p := 1) (q := 2) one_pos one_le_two
      (bumpMeasure μ φ) hm
    refine le_trans (le_of_eq ?_) this
    simp [eLpNorm'_eq_lintegral_enorm]
  calc ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ^ (2 : ℝ)
      ≤ eLpNorm' (fun s => h (x - s)) 2 (bumpMeasure μ φ) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ∫⁻ s, ‖h (x - s)‖ₑ ^ (2 : ℝ) ∂(bumpMeasure μ φ) :=
        (lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)).symm

/-- Young's inequality for a normed bump, in `L²`. -/
theorem lintegral_conv_sq_le (φ : ContDiffBump (0 : V)) {h : V → E} (hh : StronglyMeasurable h) :
    ∫⁻ x, ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ := by
  calc ∫⁻ x, ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ s, ‖h (x - s)‖ₑ ^ (2 : ℝ) ∂(bumpMeasure μ φ) ∂μ :=
        lintegral_mono fun x => enorm_conv_sq_le μ φ hh x
    _ = ∫⁻ s, ∫⁻ x, ‖h (x - s)‖ₑ ^ (2 : ℝ) ∂μ ∂(bumpMeasure μ φ) := by
        apply lintegral_lintegral_swap
        exact ((hh.comp_measurable measurable_sub).enorm.pow_const _).aemeasurable
    _ = ∫⁻ s, ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ ∂(bumpMeasure μ φ) := by
        congr 1
        funext s
        exact lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ ^ (2 : ℝ)) s
    _ = ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]

theorem eLpNorm_conv_le (φ : ContDiffBump (0 : V)) {h : V → E} (hh : StronglyMeasurable h)
    (hc : AEStronglyMeasurable (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) μ) :
    eLpNorm (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) 2 μ ≤ eLpNorm h 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hc,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (lintegral_conv_sq_le μ φ hh) (by norm_num)

/-! ## A helper: from "eventually below `η · C` for every `η > 0`" to convergence to zero -/

theorem tendsto_zero_of_eventually_le {f : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η * C) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hT : Tendsto (fun η : ℝ => ENNReal.ofReal η * C) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const this (Or.inr hC)
  obtain ⟨η, hη, hηpos⟩ := ((hT.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε.ne'))).and
    self_mem_nhdsWithin).exists
  filter_upwards [h η hηpos] with n hn
  exact hn.trans hη.le

/-! ## Dilation -/

theorem eLpNorm_comp_smul_le {g : V → E} (hg : StronglyMeasurable g) {t : ℝ} (ht : 1 / 2 ≤ t) :
    eLpNorm (fun x => g (t • x)) 2 μ ≤
      ENNReal.ofReal (2 ^ Module.finrank ℝ V) * eLpNorm g 2 μ := by
  have ht0 : t ≠ 0 := by linarith [show (0:ℝ) < 1 / 2 by norm_num]
  have hmap := Measure.map_addHaar_smul μ ht0
  have e : eLpNorm (fun x => g (t • x)) 2 μ = eLpNorm g 2 (Measure.map (t • ·) μ) :=
    (eLpNorm_map_measure hg.aestronglyMeasurable
      (measurable_const_smul t).aemeasurable).symm
  rw [e, hmap, eLpNorm_smul_measure_of_ne_top (by norm_num)]
  swap; · exact hg.aestronglyMeasurable
  rw [smul_eq_mul]
  gcongr
  have htpos : 0 < t := by linarith [show (0:ℝ) < 1 / 2 by norm_num]
  have hd : |(t ^ Module.finrank ℝ V)⁻¹| ≤ 2 ^ Module.finrank ℝ V := by
    rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg htpos.le _)), ← inv_pow]
    gcongr
    rw [inv_le_comm₀ htpos (by norm_num)]
    linarith
  have h1 : (1 : ℝ) ≤ 2 ^ Module.finrank ℝ V := one_le_pow₀ (by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [show ((1:ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) by rw [ENNReal.toReal_div]; norm_num]
  calc |(t ^ Module.finrank ℝ V)⁻¹| ^ (1 / 2 : ℝ)
      ≤ (2 ^ Module.finrank ℝ V : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hd (by norm_num)
    _ ≤ (2 ^ Module.finrank ℝ V : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = 2 ^ Module.finrank ℝ V := Real.rpow_one _

/-! ## The approximation operator `T h x = c • (φ ⋆ h) (t • x)` -/

/-- Mollify, then dilate by `t`, then multiply by `c`. -/
def approxOp (t c : ℝ) (φ : ContDiffBump (0 : V)) (h : V → E) : V → E :=
  fun x => c • (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) (t • x)

theorem continuous_conv (φ : ContDiffBump (0 : V)) {h : V → E} (hh : LocallyIntegrable h μ) :
    Continuous (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) :=
  (φ.hasCompactSupport_normed (μ := μ)).continuous_convolution_left _ φ.continuous_normed hh

theorem continuous_approxOp (t c : ℝ) (φ : ContDiffBump (0 : V)) {h : V → E}
    (hh : LocallyIntegrable h μ) : Continuous (approxOp μ t c φ h) :=
  continuous_const.smul ((continuous_conv μ φ hh).comp (continuous_const_smul t))

theorem approxOp_sub (t c : ℝ) (φ : ContDiffBump (0 : V)) {h g : V → E}
    (hh : LocallyIntegrable h μ) (hg : LocallyIntegrable g μ) :
    approxOp μ t c φ (h - g) = approxOp μ t c φ h - approxOp μ t c φ g := by
  have e1 := ConvolutionExists.distrib_add
    ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
      (hh.sub hg))
    ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hg)
  rw [sub_add_cancel] at e1
  funext x
  simp only [approxOp, Pi.sub_apply, e1, Pi.add_apply, smul_add]
  abel

theorem eLpNorm_approxOp_le {t c : ℝ} (ht : 1 / 2 ≤ t) (hc : |c| ≤ 2) (φ : ContDiffBump (0 : V))
    {h : V → E} (hh : StronglyMeasurable h) (hh2 : MemLp h 2 μ) :
    eLpNorm (approxOp μ t c φ h) 2 μ ≤
      2 * ENNReal.ofReal (2 ^ Module.finrank ℝ V) * eLpNorm h 2 μ := by
  have hcont := continuous_conv μ φ (hh2.locallyIntegrable (by norm_num))
  calc eLpNorm (approxOp μ t c φ h) 2 μ
      ≤ ‖c‖ₑ * eLpNorm (fun x => (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) (t • x)) 2 μ :=
        eLpNorm_const_smul_le' (c := c)
    _ ≤ 2 * eLpNorm (fun x => (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) (t • x)) 2 μ := by
        gcongr
        rw [Real.enorm_eq_ofReal_abs]
        calc ENNReal.ofReal |c| ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hc
          _ = 2 := by simp
    _ ≤ 2 * (ENNReal.ofReal (2 ^ Module.finrank ℝ V) * eLpNorm (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) 2 μ) := by
        gcongr
        exact eLpNorm_comp_smul_le μ hcont.stronglyMeasurable ht
    _ ≤ 2 * (ENNReal.ofReal (2 ^ Module.finrank ℝ V) * eLpNorm h 2 μ) := by
        gcongr
        exact eLpNorm_conv_le μ φ hh hcont.aestronglyMeasurable
    _ = 2 * ENNReal.ofReal (2 ^ Module.finrank ℝ V) * eLpNorm h 2 μ := by ring

/-! ## Compactly supported continuous `g`: uniform convergence on a fixed ball -/

theorem conv_eq_zero_of_norm_ge (φ : ContDiffBump (0 : V)) {g : V → E} {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → g z = 0) {y : V} (hy : R + φ.rOut ≤ ‖y‖) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) y = 0 := by
  rw [convolution_def]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : ‖s‖ < φ.rOut
  · have : R < ‖y - s‖ := by
      have := norm_sub_norm_le y s
      linarith
    simp [hR _ this]
  · have : φ.normed μ s = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq]
      simpa using hs
    simp [this]

theorem uniform_approx (φ : ℕ → ContDiffBump (0 : V)) (t c : ℕ → ℝ)
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (ht : ∀ n, t n ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht1 : Tendsto t atTop (𝓝 1)) (hc : ∀ n, |c n| ≤ 2) (hc1 : Tendsto c atTop (𝓝 1))
    {g : V → E} (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z, R < ‖z‖ → g z = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ x, dist (approxOp μ (t n) (c n) (φ n) g x) (g x) ≤ η := by
  have hu : UniformContinuous g := hgc.uniformContinuous_of_continuous hg
  obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.1 hu (η / 5) (by linarith)
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have e1 : ∀ᶠ n in atTop, (φ n).rOut < ρ := hφ.eventually (gt_mem_nhds hρ)
  have e2 : ∀ᶠ n in atTop, |1 - t n| * (2 * R + 1) < ρ := by
    have : Tendsto (fun n => |1 - t n| * (2 * R + 1)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1:ℝ))).sub ht1).abs
      simpa using this.mul_const (2 * R + 1)
    exact this.eventually (gt_mem_nhds hρ)
  have e3 : ∀ᶠ n in atTop, |c n - 1| * M ≤ η / 5 := by
    have : Tendsto (fun n => |c n - 1| * M) atTop (𝓝 0) := by
      have := ((hc1.sub_const 1).abs).mul_const M
      simpa using this
    exact this.eventually (ge_mem_nhds (by linarith))
  filter_upwards [e1, e2, e3] with n h1 h2 h3 x
  set A := (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] g with hA
  have hconv : ∀ y, ‖A y - g y‖ ≤ η / 5 := by
    intro y
    rw [← dist_eq_norm]
    apply (φ n).dist_normed_convolution_le hg.aestronglyMeasurable
    intro z hz
    exact (hρg (lt_of_lt_of_le (Metric.mem_ball.1 hz) h1.le)).le
  have ht' := ht n
  have hgt : ‖g (t n • x) - g x‖ ≤ η / 5 := by
    by_cases hx : ‖x‖ ≤ 2 * R + 1
    · rw [← dist_eq_norm]
      apply le_of_lt
      apply hρg
      rw [dist_eq_norm]
      calc ‖t n • x - x‖ = |1 - t n| * ‖x‖ := by
            rw [show t n • x - x = (t n - 1) • x by rw [sub_smul, one_smul], norm_smul,
              Real.norm_eq_abs, abs_sub_comm]
        _ ≤ |1 - t n| * (2 * R + 1) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        _ < ρ := h2
    · rw [not_le] at hx
      have hx1 : g x = 0 := hR x (by linarith)
      have hx2 : g (t n • x) = 0 := hR _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht'.1])]
        nlinarith [ht'.1, mul_nonneg (sub_nonneg.2 ht'.1) (norm_nonneg x)])
      simp only [hx1, hx2, sub_zero, norm_zero]
      linarith
  have hcn := hc n
  calc dist (approxOp μ (t n) (c n) (φ n) g x) (g x) = ‖c n • A (t n • x) - g x‖ := by
        rw [dist_eq_norm]; rfl
    _ = ‖c n • (A (t n • x) - g (t n • x)) + c n • (g (t n • x) - g x) + (c n - 1) • g x‖ := by
        congr 1
        simp only [smul_sub, sub_smul, one_smul]
        abel
    _ ≤ ‖c n • (A (t n • x) - g (t n • x))‖ + ‖c n • (g (t n • x) - g x)‖ +
          ‖(c n - 1) • g x‖ := norm_add₃_le
    _ = |c n| * ‖A (t n • x) - g (t n • x)‖ + |c n| * ‖g (t n • x) - g x‖ +
          |c n - 1| * ‖g x‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * (η / 5) + 2 * (η / 5) + |c n - 1| * M := by
        gcongr
        · exact hconv _
        · exact hM x
    _ ≤ η := by linarith

theorem tendsto_approx_Cc (φ : ℕ → ContDiffBump (0 : V)) (t c : ℕ → ℝ)
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (ht : ∀ n, t n ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht1 : Tendsto t atTop (𝓝 1)) (hc : ∀ n, |c n| ≤ 2) (hc1 : Tendsto c atTop (𝓝 1))
    {g : V → E} (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z, R < ‖z‖ → g z = 0) :
    Tendsto (fun n => eLpNorm (approxOp μ (t n) (c n) (φ n) g - g) 2 μ) atTop (𝓝 0) := by
  set S := Metric.closedBall (0 : V) (2 * R + 2)
  apply tendsto_zero_of_eventually_le (C := μ S ^ (1 / (2 : ℝ≥0∞).toReal))
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  intro η hη
  have hr1 : ∀ᶠ n in atTop, (φ n).rOut ≤ 1 := hφ.eventually (ge_mem_nhds one_pos)
  filter_upwards [uniform_approx μ φ t c hφ ht ht1 hc hc1 hg hgc hR0 hR hη, hr1] with n hn hr
  have hcont : Continuous (approxOp μ (t n) (c n) (φ n) g) :=
    continuous_approxOp μ _ _ _ (hg.locallyIntegrable)
  apply eLpNorm_sub_le_of_dist_bdd μ (by norm_num) measurableSet_closedBall.nullMeasurableSet
    hη.le (hcont.sub hg).aestronglyMeasurable hn
  · intro x hx
    by_contra hxS
    apply hx
    have hxn : 2 * R + 2 < ‖x‖ := by simpa [S] using hxS
    have ht' := ht n
    have : R + (φ n).rOut ≤ ‖t n • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht'.1])]
      nlinarith [ht'.1]
    simp only [approxOp, conv_eq_zero_of_norm_ge μ (φ n) hR this, smul_zero]
  · intro x hx
    by_contra hxS
    apply hx
    have hxn : 2 * R + 2 < ‖x‖ := by simpa [S] using hxS
    exact hR x (by linarith)

/-- **Mollify-and-dilate approximation in `L²`.** For `h ∈ L²(μ)`, bumps with `rOut → 0`, dilation
factors `t n ∈ [1/2, 2]` tending to `1` and multipliers `|c n| ≤ 2` tending to `1`, the functions
`x ↦ c n • (φ n ⋆ h) (t n • x)` tend to `h` in `L²(μ)`. -/
theorem tendsto_approx (φ : ℕ → ContDiffBump (0 : V)) (t c : ℕ → ℝ)
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (ht : ∀ n, t n ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht1 : Tendsto t atTop (𝓝 1)) (hc : ∀ n, |c n| ≤ 2) (hc1 : Tendsto c atTop (𝓝 1))
    {h : V → E} (hh : StronglyMeasurable h) (hh2 : MemLp h 2 μ) :
    Tendsto (fun n => eLpNorm (approxOp μ (t n) (c n) (φ n) h - h) 2 μ) atTop (𝓝 0) := by
  set K : ℝ≥0∞ := 2 * ENNReal.ofReal (2 ^ Module.finrank ℝ V)
  apply tendsto_zero_of_eventually_le (C := K + 2) (by simp [K, ENNReal.mul_eq_top])
  intro η hη
  have hηne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨g, hgc, hgle, hgcont, hgmem⟩ :=
    hh2.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hηne
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : V)
  have hR' : ∀ z, max R 0 < ‖z‖ → g z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzt
    have := hR hzt
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 0]
  have hT := tendsto_approx_Cc μ φ t c hφ ht ht1 hc hc1 hgcont hgc (le_max_right R 0) hR'
  filter_upwards [hT.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hη))] with n hn
  have hloc_h : LocallyIntegrable h μ := hh2.locallyIntegrable (by norm_num)
  have hloc_g : LocallyIntegrable g μ := hgcont.locallyIntegrable
  have hsplit : approxOp μ (t n) (c n) (φ n) h - h =
      approxOp μ (t n) (c n) (φ n) (h - g) + (approxOp μ (t n) (c n) (φ n) g - g) + (g - h) := by
    rw [approxOp_sub μ _ _ _ hloc_h hloc_g]
    abel
  have m1 : AEStronglyMeasurable (approxOp μ (t n) (c n) (φ n) (h - g)) μ :=
    (continuous_approxOp μ _ _ _ (hloc_h.sub hloc_g)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (approxOp μ (t n) (c n) (φ n) g - g) μ :=
    ((continuous_approxOp μ _ _ _ hloc_g).sub hgcont).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (g - h) μ :=
    (hgcont.stronglyMeasurable.sub hh).aestronglyMeasurable
  have hb1 : eLpNorm (approxOp μ (t n) (c n) (φ n) (h - g)) 2 μ ≤ K * ENNReal.ofReal η :=
    (eLpNorm_approxOp_le μ (ht n).1 (hc n) (φ n) (hh.sub hgcont.stronglyMeasurable)
      (hh2.sub hgmem)).trans (by gcongr)
  have hb3 : eLpNorm (g - h) 2 μ ≤ ENNReal.ofReal η := by
    rw [eLpNorm_sub_comm]; exact hgle
  rw [hsplit]
  calc eLpNorm (approxOp μ (t n) (c n) (φ n) (h - g) + (approxOp μ (t n) (c n) (φ n) g - g) +
        (g - h)) 2 μ
      ≤ eLpNorm (approxOp μ (t n) (c n) (φ n) (h - g) + (approxOp μ (t n) (c n) (φ n) g - g)) 2 μ
          + eLpNorm (g - h) 2 μ := by
        first
        | exact eLpNorm_add_le (by norm_num)
        | exact eLpNorm_add_le (m1.add m2) m3 (by norm_num)
    _ ≤ eLpNorm (approxOp μ (t n) (c n) (φ n) (h - g)) 2 μ +
          eLpNorm (approxOp μ (t n) (c n) (φ n) g - g) 2 μ + eLpNorm (g - h) 2 μ := by
        gcongr
        first
        | exact eLpNorm_add_le (by norm_num)
        | exact eLpNorm_add_le m1 m2 (by norm_num)
    _ ≤ K * ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by gcongr
    _ = ENNReal.ofReal η * (K + 2) := by ring

end DensityCore2
