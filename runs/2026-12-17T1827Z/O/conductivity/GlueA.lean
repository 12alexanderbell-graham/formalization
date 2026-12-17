import Readings.conductivity

/-!
# O125, reader A, Corollary 1.2: the gluing step (run 2026-12-17T1827Z)

Adjudication `runs/2026-12-12T0628Z/adjudication/O125.md`, notes 3-5, in reader A's own language,
for any open `Ω ⊆ ℝⁿ` and finitely many pairwise disjoint open `Bᵢ ⊆ Ω`.

`GoodOn B γ γ'`: every `γ`-weak solution `u` on `B` has a partner `u'` with `u' - u ∈ H¹₀(B)` and
`∫_B γ ∇u · ∇v = ∫_B γ' ∇u' · ∇v` for every `v ∈ H¹(B)` (local equality of the DN maps, with
existence of the `γ'` partner).

`sameDtoN_of_glue`: if `γ = γ'` on `Ω \ ⋃ Bᵢ`, both are conductivities on `Ω` (`0 < c ≤ · ≤ C`),
and `GoodOn (Bᵢ) γ γ'` for each `i`, then `SameDtoN Ω γ γ'`.

Proof: replace `u₀` on each `Bᵢ` by its partner (`ũ = u₀ + Σ 1_{Bᵢ}(u'ᵢ - u₀)`); `ũ - u₀ ∈ H¹₀(Ω)`
(zero extension of `H¹₀(Bᵢ)`), and `∫_Ω γ' ∇ũ·∇v = ∫_Ω γ ∇u₀·∇v` for every `v ∈ H¹(Ω)` (split
over the balls). For a `γ'` solution `u₁` with `u₀ - u₁ ∈ H¹₀(Ω)`, `h = u₁ - ũ ∈ H¹₀(Ω)` and
`∫ γ' |∇h|² = ∫ γ'∇u₁·∇h - ∫ γ ∇u₀·∇h = 0`, so `∇u₁ = ∇ũ` a.e. No Poincaré inequality, no trace.
-/

namespace GlueA

open ReaderA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

variable {n : ℕ}

/-! ## Test functions -/

theorem test_zero_outside {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) {x : E n}
    (hx : x ∉ U) : f x = 0 := by
  by_contra h
  exact hx (hf.2.2 (subset_tsupport _ h))

theorem fderiv_zero_outside {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) {x : E n}
    (hx : x ∉ U) : fderiv ℝ f x = 0 := by
  by_contra h
  exact hx (hf.2.2 (support_fderiv_subset ℝ h))

theorem gradient_zero_outside {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) {x : E n}
    (hx : x ∉ U) : gradient f x = 0 := by
  simp [gradient, fderiv_zero_outside hf hx]

theorem inner_gradient (f : E n → ℝ) (x v : E n) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

theorem test_mono {U V : Set (E n)} (h : U ⊆ V) {f : E n → ℝ} (hf : IsTestFn U f) :
    IsTestFn V f := ⟨hf.1, hf.2.1, hf.2.2.trans h⟩

theorem continuous_fderiv_apply {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (v : E n) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gradient {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hf.continuous_fderiv (by simp))

theorem hasCompactSupport_gradient {f : E n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (hf.fderiv (𝕜 := ℝ)).comp_left (by simp)

/-- Integration by parts for two test functions on `U`, on `U`. -/
theorem ibp_test {U : Set (E n)} {f ψ : E n → ℝ} (hf : IsTestFn U f) (hψ : IsTestFn U ψ)
    (v : E n) :
    ∫ x in U, f x * fderiv ℝ ψ x v = -∫ x in U, inner ℝ (gradient f x) v * ψ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_zero_outside hf hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_zero_outside hψ hx, mul_zero])]
  simp_rw [inner_gradient]
  have hdf : ∀ x, DifferentiableAt ℝ f x := fun x => (hf.1.differentiable (by simp)) x
  have hdψ : ∀ x, DifferentiableAt ℝ ψ x := fun x => (hψ.1.differentiable (by simp)) x
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_fderiv_apply hf.1 v).mul hψ.1.continuous).integrable_of_hasCompactSupport
      (hψ.2.1.mul_left)
  · exact (hf.1.continuous.mul (continuous_fderiv_apply hψ.1 v)).integrable_of_hasCompactSupport
      (hf.2.1.mul_right)
  · exact (hf.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport (hf.2.1.mul_right)
  · exact fun x _ => hdf x
  · exact fun x _ => hdψ x

theorem memLp_test {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) (μ : Measure (E n))
    [IsFiniteMeasureOnCompacts μ] : MemLp f 2 μ :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

theorem memLp_gradient_test {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f)
    (μ : Measure (E n)) [IsFiniteMeasureOnCompacts μ] : MemLp (gradient f) 2 μ :=
  (continuous_gradient hf.1).memLp_of_hasCompactSupport (hasCompactSupport_gradient hf.2.1)

theorem memLp_fderiv_test {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) (v : E n)
    (μ : Measure (E n)) [IsFiniteMeasureOnCompacts μ] : MemLp (fun x => fderiv ℝ f x v) 2 μ :=
  (continuous_fderiv_apply hf.1 v).memLp_of_hasCompactSupport (hf.2.1.fderiv_apply (𝕜 := ℝ) v)

/-! ## L² facts -/

theorem integrable_inner_of_memLp {μ : Measure (E n)} {G H : E n → E n} (hG : MemLp G 2 μ)
    (hH : MemLp H 2 μ) : Integrable (fun x => inner ℝ (G x) (H x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) hG.toLp hH.toLp).congr ?_
  filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem integrable_mul_of_memLp {μ : Measure (E n)} {f g : E n → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

/-- `|∫ f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_integral_mul_le {μ : Measure (E n)} {f g : E n → ℝ} (hf : MemLp f 2 μ)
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

/-- Passage to the limit in `∫ f g`. -/
theorem tendsto_integral_mul {μ : Measure (E n)} {F : ℕ → E n → ℝ} {f g : E n → ℝ}
    (hF : ∀ k, MemLp (F k) 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (F k - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, F k x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr : Tendsto (fun k => (eLpNorm (F k - f) 2 μ).toReal * (eLpNorm g 2 μ).toReal) atTop
      (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const
      (eLpNorm g 2 μ).toReal
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hr
  rw [Real.norm_eq_abs, ← integral_sub (integrable_mul_of_memLp (hF k) hg)
    (integrable_mul_of_memLp hf hg)]
  have := abs_integral_mul_le ((hF k).sub hf) hg
  simp only [Pi.sub_apply] at this
  simpa [sub_mul] using this

/-! ## Restriction and zero extension -/

theorem isH1_restrict {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) (hΩ : MeasurableSet Ω)
    {u : E n → ℝ} {G : E n → E n} (h : IsH1 Ω u G) : IsH1 B u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hBΩ le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hBΩ le_rfl), fun φ hφ v => ?_⟩
  have h1 := h.2.2 φ (test_mono hBΩ hφ) v
  rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hBΩ
      (fun x hx => by rw [fderiv_zero_outside hφ hx.2]; simp),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hBΩ
      (fun x hx => by rw [test_zero_outside hφ hx.2]; simp)] at h1

theorem eLpNorm_indicator_restrict {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) (hB : MeasurableSet B)
    {F : Type*} [NormedAddCommGroup F] (f : E n → F) :
    eLpNorm (B.indicator f) 2 (volume.restrict Ω) = eLpNorm f 2 (volume.restrict B) := by
  first
    | rw [eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
    | rw [eLpNorm_indicator_eq_eLpNorm_restrict hB]
  rw [Measure.restrict_restrict hB, inter_eq_self_of_subset_left hBΩ]

theorem memLp_indicator_restrict {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) (hB : MeasurableSet B)
    {F : Type*} [NormedAddCommGroup F] {f : E n → F} (hf : MemLp f 2 (volume.restrict B)) :
    MemLp (B.indicator f) 2 (volume.restrict Ω) := by
  first
    | refine (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 ?_
    | refine (memLp_indicator_iff_restrict hB).2 ?_
  rwa [Measure.restrict_restrict hB, inter_eq_self_of_subset_left hBΩ]

/-- Zero extension of an `H¹₀(B)` pair is an `H¹₀(Ω)` pair. -/
theorem isH10_indicator {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) (hB : MeasurableSet B)
    {w : E n → ℝ} {Gw : E n → E n} (h : IsH10 B w Gw) :
    IsH10 Ω (B.indicator w) (B.indicator Gw) := by
  obtain ⟨⟨hw, hGw, -⟩, φ, hφ, h1, h2⟩ := h
  have e1 : ∀ k, φ k - B.indicator w = B.indicator (φ k - w) := by
    intro k; ext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, test_zero_outside (hφ k) hx]
  have e2 : ∀ k, gradient (φ k) - B.indicator Gw = B.indicator (gradient (φ k) - Gw) := by
    intro k; ext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, gradient_zero_outside (hφ k) hx]
  refine ⟨⟨memLp_indicator_restrict hBΩ hB hw, memLp_indicator_restrict hBΩ hB hGw,
    fun ψ hψ v => ?_⟩, φ, fun k => test_mono hBΩ (hφ k), ?_, ?_⟩
  · -- the weak gradient identity on `Ω`, as a limit of integration by parts
    have hL : Tendsto (fun k => ∫ x in Ω, φ k x * fderiv ℝ ψ x v) atTop
        (𝓝 (∫ x in Ω, B.indicator w x * fderiv ℝ ψ x v)) :=
      tendsto_integral_mul (fun k => memLp_test (hφ k) _) (memLp_indicator_restrict hBΩ hB hw)
        (memLp_fderiv_test hψ v _) (by simpa [e1, eLpNorm_indicator_restrict hBΩ hB] using h1)
    have hR : Tendsto (fun k => ∫ x in Ω, inner ℝ (gradient (φ k) x) v * ψ x) atTop
        (𝓝 (∫ x in Ω, inner ℝ (B.indicator Gw x) v * ψ x)) := by
      have hG' : MemLp (B.indicator Gw) 2 (volume.restrict Ω) := memLp_indicator_restrict hBΩ hB hGw
      refine tendsto_integral_mul (fun k => (memLp_gradient_test (hφ k) _).inner_const v)
        (hG'.inner_const v) (memLp_test hψ _) ?_
      have hle : ∀ k, eLpNorm ((fun x => inner ℝ (gradient (φ k) x) v) -
          fun x => inner ℝ (B.indicator Gw x) v) 2 (volume.restrict Ω) ≤
          ‖v‖₊ • eLpNorm (gradient (φ k) - B.indicator Gw) 2 (volume.restrict Ω) := by
        intro k
        have e : ((fun x => inner ℝ (gradient (φ k) x) v) - fun x => inner ℝ (B.indicator Gw x) v) =
            fun x => inner ℝ ((gradient (φ k) - B.indicator Gw) x) v := by
          ext x; simp [inner_sub_left]
        rw [e]
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          ((((memLp_gradient_test (hφ k) _).sub hG').inner_const v).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_) 2
        rw [← NNReal.coe_le_coe]
        push_cast
        have := norm_inner_le_norm (𝕜 := ℝ) ((gradient (φ k) - B.indicator Gw) x) v
        linarith [mul_comm ‖v‖ ‖(gradient (φ k) - B.indicator Gw) x‖]
      have h0 : Tendsto (fun k => ‖v‖₊ • eLpNorm (gradient (φ k) - B.indicator Gw) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
        have h2' : Tendsto (fun k => eLpNorm (gradient (φ k) - B.indicator Gw) 2
            (volume.restrict Ω)) atTop (𝓝 0) := by
          simpa [e2, eLpNorm_indicator_restrict hBΩ hB] using h2
        have := ENNReal.Tendsto.const_mul h2' (Or.inr ENNReal.coe_ne_top) (a := (‖v‖₊ : ℝ≥0∞))
        simpa [ENNReal.smul_def] using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) hle
    have hk : ∀ k, ∫ x in Ω, φ k x * fderiv ℝ ψ x v =
        -∫ x in Ω, inner ℝ (gradient (φ k) x) v * ψ x := fun k =>
      ibp_test (test_mono hBΩ (hφ k)) hψ v
    simp_rw [hk] at hL
    exact tendsto_nhds_unique hL hR.neg
  · simpa [e1, eLpNorm_indicator_restrict hBΩ hB] using h1
  · simpa [e2, eLpNorm_indicator_restrict hBΩ hB] using h2

end GlueA
