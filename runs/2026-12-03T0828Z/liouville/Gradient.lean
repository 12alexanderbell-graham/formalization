import Closure.LiouMeanValue

/-!
# Gradient estimates for harmonic functions

From the mean value property `u = ρ_R ⋆ u` we derive smoothness of harmonic functions,
harmonicity of their partial derivatives, and the gradient estimate
`|∂ᵢu(x)| ≤ K R⁻¹ sup_{B(x,R)} |u|`, which yields polynomial growth bounds for `∂ᵢu`
and the vanishing of `∂ᵢu` for bounded `u`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Convolution

namespace HarmonicMV

noncomputable section

/-- Partial derivative in the `i`-th coordinate direction. -/
def pd {n : ℕ} (i : Fin n) (f : E n → ℝ) : E n → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Harmonic: `C²` with vanishing coordinate Laplacian. -/
def Harm {n : ℕ} (u : E n → ℝ) : Prop := ContDiff ℝ 2 u ∧ ∀ x, ∑ i, pd i (pd i u) x = 0

/-- Polynomial growth of degree `k`. -/
def Growth {n : ℕ} (k : ℕ) (u : E n → ℝ) : Prop := ∃ C : ℝ, ∀ x, |u x| ≤ C * (1 + ‖x‖) ^ k

/-! ### The fixed kernel -/

/-- The mean value kernel. -/
def ρk (n : ℕ) : E n → ℝ := Classical.choose (exists_mean_value_kernel n)

theorem ρk_spec (n : ℕ) : ContDiff ℝ ∞ (ρk n) ∧ HasCompactSupport (ρk n) ∧
    tsupport (ρk n) ⊆ Metric.closedBall 0 1 ∧ (∀ y, 0 ≤ ρk n y) ∧ ∫ y, ρk n y = 1 ∧
    ∀ u : E n → ℝ, ContDiff ℝ 2 u → (∀ x, lap u x = 0) →
      ∀ R : ℝ, 0 < R → ∀ x, u x = ∫ y, (R⁻¹ ^ n * ρk n (R⁻¹ • y)) * u (x - y) :=
  Classical.choose_spec (exists_mean_value_kernel n)

theorem ρk_contDiff (n : ℕ) : ContDiff ℝ ∞ (ρk n) := (ρk_spec n).1

theorem ρk_hasCompactSupport (n : ℕ) : HasCompactSupport (ρk n) := (ρk_spec n).2.1

theorem ρk_tsupport (n : ℕ) : tsupport (ρk n) ⊆ Metric.closedBall 0 1 := (ρk_spec n).2.2.1

/-- Rescaled kernel `ρ_R y = R⁻ⁿ ρ(R⁻¹ y)`. -/
def rk (n : ℕ) (R : ℝ) (y : E n) : ℝ := R⁻¹ ^ n * ρk n (R⁻¹ • y)

theorem rk_contDiff (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (rk n R) :=
  contDiff_const.mul ((ρk_contDiff n).comp (contDiff_const_smul R⁻¹))

theorem rk_hasCompactSupport (n : ℕ) {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (rk n R) :=
  ((ρk_hasCompactSupport n).comp_smul (inv_ne_zero hR)).mul_left

theorem rk_fderiv_apply (n : ℕ) (R : ℝ) (t v : E n) :
    fderiv ℝ (rk n R) t v = R⁻¹ ^ n * (R⁻¹ * fderiv ℝ (ρk n) (R⁻¹ • t) v) := by
  have hd : Differentiable ℝ (ρk n) := (ρk_contDiff n).differentiable (by simp)
  have h : HasFDerivAt (rk n R)
      ((R⁻¹ ^ n) • ((fderiv ℝ (ρk n) (R⁻¹ • t)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (E n)))) t :=
    ((hd (R⁻¹ • t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_smul R⁻¹)).const_mul (R⁻¹ ^ n)
  rw [h.fderiv]
  simp

/-- The mean value property as a convolution identity. -/
theorem eq_convolution {n : ℕ} {u : E n → ℝ} (h : Harm u) {R : ℝ} (hR : 0 < R) :
    u = rk n R ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, rk]
  exact (ρk_spec n).2.2.2.2.2 u h.1 h.2 R hR x

/-- Harmonic functions are smooth. -/
theorem harm_contDiff_top {n : ℕ} {u : E n → ℝ} (h : Harm u) : ContDiff ℝ ∞ u := by
  rw [eq_convolution h one_pos]
  exact (rk_hasCompactSupport n one_ne_zero).contDiff_convolution_left _ (rk_contDiff n 1)
    h.1.continuous.locallyIntegrable

/-- Derivative formula. -/
theorem pd_eq_integral {n : ℕ} {u : E n → ℝ} (h : Harm u) {R : ℝ} (hR : 0 < R) (i : Fin n)
    (x : E n) :
    pd i u x = ∫ t, fderiv ℝ (rk n R) t (EuclideanSpace.single i 1) * u (x - t) := by
  have hu : Continuous u := h.1.continuous
  have hd := (rk_hasCompactSupport n hR.ne').hasFDerivAt_convolution_left
    (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) ((rk_contDiff n R).of_le (by simp))
    hu.locallyIntegrable x
  have hint := ((rk_hasCompactSupport n hR.ne').fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) (μ := volume)
    ((rk_contDiff n R).continuous_fderiv (by simp)) hu.locallyIntegrable x
  have h1 : fderiv ℝ u x = (fderiv ℝ (rk n R) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n),
      volume] u) x := by
    rw [← hd.fderiv, ← eq_convolution h hR]
  unfold pd
  rw [h1, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp [mul_comm]

/-! ### Gradient estimate -/

theorem exists_fderiv_ρk_bound (n : ℕ) : ∃ M, ∀ z, ‖fderiv ℝ (ρk n) z‖ ≤ M :=
  ((ρk_contDiff n).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((ρk_hasCompactSupport n).fderiv ℝ)

theorem fderiv_ρk_eq_zero {n : ℕ} {z : E n} (hz : 1 < ‖z‖) : fderiv ℝ (ρk n) z = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := ρk_tsupport n (tsupport_fderiv_subset (𝕜 := ℝ) hmem)
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- Gradient estimate: `|∂ᵢu(x)| ≤ K R⁻¹ sup_{B(x,R)} |u|`. -/
theorem pd_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E n → ℝ, Harm u → ∀ (i : Fin n) (R : ℝ)
    (x : E n) (B : ℝ), 0 < R → (∀ y ∈ closedBall x R, |u y| ≤ B) → |pd i u x| ≤ K * R⁻¹ * B := by
  obtain ⟨M, hM⟩ := exists_fderiv_ρk_bound n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * volume.real (ball (0 : E n) 1), mul_nonneg hM0 measureReal_nonneg, ?_⟩
  intro u h i R x B hR hB
  rw [pd_eq_integral h hR i x]
  have hbound : ∀ t, ‖fderiv ℝ (rk n R) t (EuclideanSpace.single i 1) * u (x - t)‖ ≤
      (closedBall (0 : E n) R).indicator (fun _ => R⁻¹ ^ n * R⁻¹ * M * B) t := by
    intro t
    by_cases ht : t ∈ closedBall (0 : E n) R
    · rw [indicator_of_mem ht, rk_fderiv_apply]
      have h1 : ‖fderiv ℝ (ρk n) (R⁻¹ • t) (EuclideanSpace.single i 1)‖ ≤ M := by
        refine ((fderiv ℝ (ρk n) (R⁻¹ • t)).le_opNorm _).trans ?_
        simpa using hM (R⁻¹ • t)
      have h2 : ‖u (x - t)‖ ≤ B := by
        rw [Real.norm_eq_abs]; apply hB
        simpa [mem_closedBall, dist_eq_norm] using ht
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ R⁻¹ ^ n),
        Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ R⁻¹)]
      calc R⁻¹ ^ n * (R⁻¹ * ‖fderiv ℝ (ρk n) (R⁻¹ • t) (EuclideanSpace.single i 1)‖)
            * ‖u (x - t)‖
          ≤ R⁻¹ ^ n * (R⁻¹ * M) * B := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem ht, rk_fderiv_apply, fderiv_ρk_eq_zero]
      · simp
      · rw [mem_closedBall, dist_zero_right, not_le] at ht
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_eq_div, one_lt_div hR]
        exact ht
  have hint : Integrable ((closedBall (0 : E n) R).indicator (fun _ => R⁻¹ ^ n * R⁻¹ * M * B)) :=
    (integrableOn_const (μ := volume) measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hI := norm_integral_le_of_norm_le hint (ae_of_all _ hbound)
  rw [integral_indicator_const _ measurableSet_closedBall,
    Measure.addHaar_real_closedBall volume 0 hR.le, finrank_euclideanSpace_fin,
    Real.norm_eq_abs] at hI
  refine hI.trans (le_of_eq ?_)
  rw [smul_eq_mul, inv_pow]
  have : R ^ n ≠ 0 := by positivity
  field_simp

/-- Polynomial growth drops by one degree under differentiation. -/
theorem growth_pd {n k : ℕ} {u : E n → ℝ} (h : Harm u) (hg : Growth (k + 1) u) (i : Fin n) :
    Growth k (pd i u) := by
  obtain ⟨K, hK0, hK⟩ := pd_bound n
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨K * C * 2 ^ (k + 1), fun x => ?_⟩
  set R := 1 + ‖x‖ with hRdef
  have hR : 0 < R := by positivity
  have hb := hK u h i R x (C * (2 * R) ^ (k + 1)) hR (fun y hy => by
    refine (hC y).trans ?_
    gcongr
    rw [mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le y x
    linarith)
  calc |pd i u x| ≤ K * R⁻¹ * (C * (2 * R) ^ (k + 1)) := hb
    _ = K * C * 2 ^ (k + 1) * R ^ k := by
      rw [mul_pow, pow_succ R]; field_simp

/-- Bounded harmonic functions have vanishing partial derivatives. -/
theorem pd_eq_zero_of_bounded {n : ℕ} {u : E n → ℝ} (h : Harm u) (hg : Growth 0 u) (i : Fin n) :
    pd i u = 0 := by
  funext x
  rw [Pi.zero_apply]
  obtain ⟨K, hK0, hK⟩ := pd_bound n
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hb : ∀ R > 0, |pd i u x| ≤ K * R⁻¹ * C := fun R hR =>
    hK u h i R x C hR (fun y _ => by simpa using hC y)
  by_contra hne
  have ha : 0 < |pd i u x| := abs_pos.2 hne
  have hKC : 0 < K * C + 1 := by positivity
  have h1 := hb ((K * C + 1) / |pd i u x|) (by positivity)
  rw [inv_div] at h1
  have h2 : K * (|pd i u x| / (K * C + 1)) * C = |pd i u x| - |pd i u x| / (K * C + 1) := by
    field_simp; ring
  have h3 : 0 < |pd i u x| / (K * C + 1) := by positivity
  linarith

/-! ### Derivatives of harmonic functions are harmonic -/

theorem pd_pd_eq_fderiv2 {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin n) (x : E n) :
    pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold pd
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

theorem pd_comm {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin n) :
    pd a (pd b f) = pd b (pd a f) := by
  funext x
  rw [pd_pd_eq_fderiv2 hf, pd_pd_eq_fderiv2 hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem pd_contDiff {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem harm_pd {n : ℕ} {u : E n → ℝ} (h : Harm u) (i : Fin n) : Harm (pd i u) := by
  have hu := harm_contDiff_top h
  have hu2 : ∀ j, ContDiff ℝ ∞ (pd j u) := fun j => pd_contDiff hu j
  refine ⟨(hu2 i).of_le (by simp), fun x => ?_⟩
  have key : ∀ j, pd j (pd j (pd i u)) = pd i (pd j (pd j u)) := by
    intro j
    rw [pd_comm (hu.of_le (by simp)) j i, pd_comm ((hu2 j).of_le (by simp)) j i]
  rw [Finset.sum_congr rfl (fun j _ => congrFun (key j) x)]
  have hsum : (fun y => ∑ j, pd j (pd j u) y) = fun _ => 0 := funext h.2
  have hs : pd i (fun y => ∑ j, pd j (pd j u) y) x = ∑ j, pd i (pd j (pd j u)) x := by
    show fderiv ℝ (fun y => ∑ j, pd j (pd j u) y) x (EuclideanSpace.single i 1) =
      ∑ j, fderiv ℝ (pd j (pd j u)) x (EuclideanSpace.single i 1)
    rw [fderiv_fun_sum (fun j _ =>
      ((pd_contDiff (hu2 j) j).differentiable (by simp)) x)]
    simp
  rw [← hs, hsum]
  simp [pd]

end

end HarmonicMV

#print axioms HarmonicMV.harm_contDiff_top
#print axioms HarmonicMV.harm_pd
#print axioms HarmonicMV.growth_pd
#print axioms HarmonicMV.pd_eq_zero_of_bounded
