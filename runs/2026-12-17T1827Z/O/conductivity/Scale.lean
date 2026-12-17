import Closure.ConductivityGlueA3

/-!
# O125, reader A: `GoodOn` transported along an affine map `x ↦ s • x + c` (run 2026-12-17T1827Z)
-/

namespace ScaleA

open ReaderA MeasureTheory Filter Topology Set GlueA
open scoped ContDiff ENNReal

variable {n : ℕ} (s : ℝ) (c : E n)

/-- The affine map `x ↦ s • x + c`. -/
def aff (x : E n) : E n := s • x + c

/-- Its homeomorphism (`s ≠ 0`). -/
noncomputable def affH (hs : s ≠ 0) : E n ≃ₜ E n :=
  (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addRight c)

theorem affH_apply (hs : s ≠ 0) (x : E n) : affH s c hs x = aff s c x := rfl

theorem aff_inv (hs : s ≠ 0) (y : E n) : aff s c (aff s⁻¹ (-(s⁻¹ • c)) y) = y := by
  simp [aff, smul_add, smul_smul, mul_inv_cancel₀ hs]

theorem inv_aff (hs : s ≠ 0) (x : E n) : aff s⁻¹ (-(s⁻¹ • c)) (aff s c x) = x := by
  simp [aff, smul_add, smul_smul, inv_mul_cancel₀ hs]

theorem me (hs : s ≠ 0) : MeasurableEmbedding (aff s c : E n → E n) :=
  (affH s c hs).measurableEmbedding

/-- The Jacobian factor. -/
noncomputable def jac : ℝ≥0∞ := ENNReal.ofReal |(s ^ n)⁻¹|

theorem jac_ne_zero (hs : s ≠ 0) : jac (n := n) s ≠ 0 := by
  simp only [jac, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.2 (inv_ne_zero (pow_ne_zero n hs))

theorem jac_ne_top : jac (n := n) s ≠ ⊤ := ENNReal.ofReal_ne_top

theorem map_vol (hs : s ≠ 0) : Measure.map (aff s c) (volume : Measure (E n)) = jac (n := n) s • volume := by
  have e : (aff s c : E n → E n) = (· + c) ∘ (s • ·) := rfl
  rw [e, ← Measure.map_map (measurable_add_const c) (measurable_const_smul s),
    Measure.map_addHaar_smul _ hs, Measure.map_smul, map_add_right_eq_self, finrank_euclideanSpace,
    Fintype.card_fin]
  · rfl
  · exact (measurable_add_const c).aemeasurable

theorem map_restrict (hs : s ≠ 0) {V : Set (E n)} (hV : MeasurableSet V) :
    Measure.map (aff s c) (volume.restrict (aff s c ⁻¹' V)) = jac (n := n) s • volume.restrict V := by
  rw [← (me s c hs).restrict_map, map_vol s c hs, Measure.restrict_smul]

theorem integral_comp (hs : s ≠ 0) {V : Set (E n)} (hV : MeasurableSet V) (f : E n → ℝ) :
    ∫ x in aff s c ⁻¹' V, f (aff s c x) = (jac (n := n) s).toReal * ∫ y in V, f y := by
  rw [← (me s c hs).integral_map, map_restrict s c hs hV, integral_smul_measure, smul_eq_mul]

theorem eLpNorm_comp (hs : s ≠ 0) {V : Set (E n)} (hV : MeasurableSet V) {F : Type*}
    [NormedAddCommGroup F] {f : E n → F} (hf : AEStronglyMeasurable f (volume.restrict V)) :
    eLpNorm (f ∘ aff s c) 2 (volume.restrict (aff s c ⁻¹' V)) =
      jac (n := n) s ^ (1 / (2 : ℝ)) * eLpNorm f 2 (volume.restrict V) := by
  rw [← eLpNorm_map_measure (by rw [map_restrict s c hs hV]; exact hf.smul_measure _)
      (me s c hs).measurable.aemeasurable, map_restrict s c hs hV,
    eLpNorm_smul_measure_of_ne_zero (jac_ne_zero s hs)]
  simp [smul_eq_mul]

theorem memLp_comp (hs : s ≠ 0) {V : Set (E n)} (hV : MeasurableSet V) {F : Type*}
    [NormedAddCommGroup F] {f : E n → F} (hf : MemLp f 2 (volume.restrict V)) :
    MemLp (f ∘ aff s c) 2 (volume.restrict (aff s c ⁻¹' V)) := by
  show eLpNorm _ 2 _ < ⊤
  rw [eLpNorm_comp s c hs hV hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (jac_ne_top s)) hf

theorem tendsto_comp (hs : s ≠ 0) {V : Set (E n)} (hV : MeasurableSet V) {F : Type*}
    [NormedAddCommGroup F] {f : ℕ → E n → F} (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict V))
    (h : Tendsto (fun k => eLpNorm (f k) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k ∘ aff s c) 2 (volume.restrict (aff s c ⁻¹' V))) atTop (𝓝 0) := by
  simp_rw [eLpNorm_comp s c hs hV (hf _)]
  have := ENNReal.Tendsto.const_mul h
    (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (jac_ne_top s)).ne) (a := jac (n := n) s ^ (1 / (2 : ℝ)))
  simpa using this

/-! ## Test functions and derivatives -/

theorem contDiff_aff : ContDiff ℝ ∞ (aff s c : E n → E n) :=
  (contDiff_id.const_smul s).add contDiff_const

theorem hasFDerivAt_aff (x : E n) :
    HasFDerivAt (aff s c) (s • ContinuousLinearMap.id ℝ (E n)) x :=
  ((hasFDerivAt_id x).const_smul s).add_const c

theorem fderiv_comp_aff {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x v : E n) :
    fderiv ℝ (ψ ∘ aff s c) x v = s * fderiv ℝ ψ (aff s c x) v := by
  have hd : DifferentiableAt ℝ ψ (aff s c x) := (hψ.differentiable (by simp)) _
  rw [(hd.hasFDerivAt.comp x (hasFDerivAt_aff s c x)).fderiv]
  simp [ContinuousLinearMap.comp_apply, map_smul]

theorem gradient_comp_aff {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : E n) :
    gradient (ψ ∘ aff s c) x = s • gradient ψ (aff s c x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, fderiv_comp_aff s c hψ, real_inner_smul_left, inner_gradient]

theorem test_comp (hs : s ≠ 0) {V : Set (E n)} {ψ : E n → ℝ} (hψ : IsTestFn V ψ) :
    IsTestFn (aff s c ⁻¹' V) (ψ ∘ aff s c) := by
  refine ⟨hψ.1.comp (contDiff_aff s c), ?_, ?_⟩
  · have := hψ.2.1.comp_homeomorph (affH s c hs)
    exact this
  · have e : tsupport (ψ ∘ aff s c) = aff s c ⁻¹' tsupport ψ :=
      tsupport_comp_eq_preimage ψ (affH s c hs)
    rw [e]
    exact preimage_mono hψ.2.2

end ScaleA
