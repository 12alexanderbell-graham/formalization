import Mathlib

/-!
# Weighted mean value property for harmonic functions on `ℝⁿ`

We construct a smooth, nonnegative, compactly supported (in the closed unit ball) radial kernel
`ρ` with `∫ ρ = 1` such that every `C²` function `u : ℝⁿ → ℝ` with vanishing coordinate Laplacian
satisfies `u x = ∫ ρ_R(y) u(x - y) dy` for every `R > 0`, where `ρ_R y = R⁻ⁿ ρ(R⁻¹ y)`.

Proof: `F(R) = ∫ ρ(z) u(x - R z) dz` is differentiable in `R ∈ ℝ` with
`F'(R) = -∫ ρ(z) Du(x - R z) z dz`. Since `ρ(z) z = ∇Ψ(z)` for the compactly supported `C¹`
radial function `Ψ(z) = G(‖z‖²)`, `G(s) = (c/2) ∫₁ˢ θ`, integration by parts (one coordinate
direction at a time) gives `F'(R) = -R ∫ Ψ(z) Δu(x - R z) dz = 0`. Hence `F` is constant on `ℝ`
and `F(R) = F(0) = u x`. A change of variables gives the stated form.

Note: the smoothness class is `∞` (`C^∞`), not `⊤`: in current Mathlib `⊤ = ω` means analytic,
and a compactly supported analytic function on `ℝⁿ` (`n ≥ 1`) vanishes identically.
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HarmonicMV

noncomputable section

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coordinate Laplacian. -/
def lap {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-! ### The radial profile and the kernel -/

/-- Radial profile: smooth, `≥ 0`, `= 1` at `0`, vanishing on `[1, ∞)`. -/
def prof (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

theorem prof_contDiff : ContDiff ℝ ∞ prof :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem prof_continuous : Continuous prof := prof_contDiff.continuous

theorem prof_nonneg (s : ℝ) : 0 ≤ prof s := Real.smoothTransition.nonneg _

theorem prof_eq_zero {s : ℝ} (hs : 1 ≤ s) : prof s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem prof_zero : prof 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

/-- Unnormalised kernel. -/
def rho0 {n : ℕ} (z : E n) : ℝ := prof (‖z‖ ^ 2)

theorem rho0_contDiff (n : ℕ) : ContDiff ℝ ∞ (rho0 (n := n)) :=
  prof_contDiff.comp (contDiff_norm_sq ℝ)

theorem rho0_continuous (n : ℕ) : Continuous (rho0 (n := n)) := (rho0_contDiff n).continuous

theorem rho0_eq_zero {n : ℕ} {z : E n} (hz : 1 ≤ ‖z‖) : rho0 z = 0 :=
  prof_eq_zero (one_le_pow₀ hz)

theorem support_rho0_subset (n : ℕ) : Function.support (rho0 (n := n)) ⊆ closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (rho0_eq_zero (le_of_lt (not_le.mp h)))

theorem tsupport_rho0_subset (n : ℕ) : tsupport (rho0 (n := n)) ⊆ closedBall 0 1 :=
  closure_minimal (support_rho0_subset n) isClosed_closedBall

theorem rho0_hasCompactSupport (n : ℕ) : HasCompactSupport (rho0 (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by
    by_contra h
    exact hz (support_rho0_subset n h)

theorem integral_rho0_pos (n : ℕ) : 0 < ∫ z : E n, rho0 z := by
  apply (rho0_continuous n).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (rho0_hasCompactSupport n) (fun z => prof_nonneg _) (x := 0)
  simp [rho0, prof_zero]

/-- Normalising constant. -/
def cst (n : ℕ) : ℝ := (∫ z : E n, rho0 z)⁻¹

theorem cst_pos (n : ℕ) : 0 < cst n := inv_pos.2 (integral_rho0_pos n)

/-- The mean value kernel `ρ`. -/
def kernel (n : ℕ) (z : E n) : ℝ := cst n * rho0 z

theorem kernel_contDiff (n : ℕ) : ContDiff ℝ ∞ (kernel n) :=
  contDiff_const.mul (rho0_contDiff n)

theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := (kernel_contDiff n).continuous

theorem kernel_nonneg (n : ℕ) (z : E n) : 0 ≤ kernel n z :=
  mul_nonneg (cst_pos n).le (prof_nonneg _)

theorem kernel_eq_zero {n : ℕ} {z : E n} (hz : 1 ≤ ‖z‖) : kernel n z = 0 := by
  simp [kernel, rho0_eq_zero hz]

theorem support_kernel_subset (n : ℕ) : Function.support (kernel n) ⊆ closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (kernel_eq_zero (le_of_lt (not_le.mp h)))

theorem tsupport_kernel_subset (n : ℕ) : tsupport (kernel n) ⊆ closedBall 0 1 :=
  closure_minimal (support_kernel_subset n) isClosed_closedBall

theorem kernel_hasCompactSupport (n : ℕ) : HasCompactSupport (kernel n) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by
    by_contra h
    exact hz (support_kernel_subset n h)

theorem integral_kernel (n : ℕ) : ∫ z : E n, kernel n z = 1 := by
  simp only [kernel]
  rw [integral_const_mul, cst, inv_mul_cancel₀ (integral_rho0_pos n).ne']

/-! ### Integrability helpers -/

theorem integrable_mul_of_left {n : ℕ} {f g : E n → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hg : Continuous g) : Integrable (fun z => f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hfs.mul_right (f' := g))

theorem integrable_mul_of_right {n : ℕ} {f g : E n → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgs : HasCompactSupport g) : Integrable (fun z => f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hgs.mul_left (f := f))

/-! ### The potential `Ψ` with `∇Ψ(z) = ρ(z) z` -/

/-- One-variable primitive. -/
def G (n : ℕ) (s : ℝ) : ℝ := cst n / 2 * ∫ t in (1 : ℝ)..s, prof t

theorem G_hasDerivAt (n : ℕ) (s : ℝ) : HasDerivAt (G n) (cst n / 2 * prof s) s :=
  ((prof_continuous.integral_hasStrictDerivAt 1 s).hasDerivAt).const_mul (cst n / 2)

theorem G_eq_zero (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : G n s = 0 := by
  have : ∫ t in (1 : ℝ)..s, prof t = ∫ t in (1 : ℝ)..s, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hs] at ht
      exact prof_eq_zero ht.1
  simp [G, this]

/-- The potential `Ψ(z) = G(‖z‖²)`. -/
def Psi (n : ℕ) (z : E n) : ℝ := G n (‖z‖ ^ 2)

theorem Psi_hasFDerivAt (n : ℕ) (z : E n) :
    HasFDerivAt (Psi n) ((cst n / 2 * prof (‖z‖ ^ 2)) • (2 • innerSL ℝ z)) z :=
  (G_hasDerivAt n _).comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt

theorem Psi_differentiable (n : ℕ) : Differentiable ℝ (Psi n) :=
  fun z => (Psi_hasFDerivAt n z).differentiableAt

theorem Psi_continuous (n : ℕ) : Continuous (Psi n) := (Psi_differentiable n).continuous

theorem fderiv_Psi_apply (n : ℕ) (z v : E n) :
    fderiv ℝ (Psi n) z v = kernel n z * ⟪z, v⟫ := by
  rw [(Psi_hasFDerivAt n z).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, kernel, rho0]
  ring

theorem Psi_hasCompactSupport (n : ℕ) : HasCompactSupport (Psi n) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact G_eq_zero n (one_le_pow₀ hz.le)

/-! ### Coordinates -/

theorem clm_apply_eq_sum {n : ℕ} (L : E n →L[ℝ] ℝ) (z : E n) :
    L z = ∑ i, ⟪z, EuclideanSpace.single i 1⟫ * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' z]
  simp [map_sum, real_inner_comm]

/-! ### The key identity: `∫ ρ(z) Du(x - R z) z dz = 0` for harmonic `u` -/

theorem integral_kernel_mul_fderiv_eq_zero {n : ℕ} (u : E n → ℝ) (hu : ContDiff ℝ 2 u)
    (hlap : ∀ x, lap u x = 0) (x : E n) (R : ℝ) :
    ∫ z, kernel n z * fderiv ℝ u (x - R • z) z = 0 := by
  set e : Fin n → E n := fun i => EuclideanSpace.single i 1 with he
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hdu : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ u y (e i)) :=
    fun i => hu1.clm_apply contDiff_const
  have hdu_diff : ∀ i, Differentiable ℝ (fun y => fderiv ℝ u y (e i)) :=
    fun i => (hdu i).differentiable (by norm_num)
  have hdu_cont : ∀ i, Continuous (fun y => fderiv ℝ u y (e i)) := fun i => (hdu i).continuous
  have hD_cont : ∀ i, Continuous (fderiv ℝ (fun y => fderiv ℝ u y (e i))) :=
    fun i => (hdu i).continuous_fderiv (by norm_num)
  have haff : ∀ w : E n, HasFDerivAt (fun w : E n => x - R • w)
      (-(R • ContinuousLinearMap.id ℝ (E n))) w := fun w =>
    ((hasFDerivAt_id w).const_smul R).const_sub x
  have haff_cont : Continuous (fun w : E n => x - R • w) := by fun_prop
  -- g_i w = ∂_i u (x - R w)
  have hg : ∀ i (w : E n), HasFDerivAt (fun w => fderiv ℝ u (x - R • w) (e i))
      ((fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • w)).comp
        (-(R • ContinuousLinearMap.id ℝ (E n)))) w :=
    fun i w => (((hdu_diff i) (x - R • w)).hasFDerivAt.comp w (haff w) :)
  have hg_apply : ∀ i (w : E n), fderiv ℝ (fun w => fderiv ℝ u (x - R • w) (e i)) w (e i) =
      -R * fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • w) (e i) := by
    intro i w
    rw [(hg i w).fderiv]
    simp
  -- expand in coordinates
  have h1 : (fun z => kernel n z * fderiv ℝ u (x - R • z) z) =
      fun z => ∑ i, fderiv ℝ u (x - R • z) (e i) * fderiv ℝ (Psi n) z (e i) := by
    funext z
    rw [clm_apply_eq_sum (fderiv ℝ u (x - R • z)) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_Psi_apply]
    ring
  rw [h1, integral_finsetSum]
  swap
  · intro i _
    have : (fun z => fderiv ℝ u (x - R • z) (e i) * fderiv ℝ (Psi n) z (e i)) =
        fun z => fderiv ℝ u (x - R • z) (e i) * (kernel n z * ⟪z, e i⟫) := by
      funext z; rw [fderiv_Psi_apply]
    rw [this]
    exact integrable_mul_of_right ((hdu_cont i).comp haff_cont)
      ((kernel_continuous n).mul (by fun_prop))
      ((kernel_hasCompactSupport n).mul_right)
  -- integrate by parts in each direction
  have h2 : ∀ i, ∫ z, fderiv ℝ u (x - R • z) (e i) * fderiv ℝ (Psi n) z (e i) =
      R * ∫ z, fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • z) (e i) * Psi n z := by
    intro i
    have hD : Continuous fun z : E n => fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • z) (e i) :=
      ((hD_cont i).comp haff_cont).clm_apply continuous_const
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
    · simp_rw [hg_apply]
      rw [← integral_neg, ← integral_const_mul]
      congr 1; funext z; ring
    · simp_rw [hg_apply]
      exact integrable_mul_of_right (continuous_const.mul hD) (Psi_continuous n)
        (Psi_hasCompactSupport n)
    · have : (fun z => fderiv ℝ u (x - R • z) (e i) * fderiv ℝ (Psi n) z (e i)) =
          fun z => fderiv ℝ u (x - R • z) (e i) * (kernel n z * ⟪z, e i⟫) := by
        funext z; rw [fderiv_Psi_apply]
      rw [this]
      exact integrable_mul_of_right ((hdu_cont i).comp haff_cont)
        ((kernel_continuous n).mul (by fun_prop))
        ((kernel_hasCompactSupport n).mul_right)
    · exact integrable_mul_of_right ((hdu_cont i).comp haff_cont) (Psi_continuous n)
        (Psi_hasCompactSupport n)
    · exact fun w _ => (hg i w).differentiableAt
    · exact fun w _ => Psi_differentiable n w
  simp_rw [h2]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · have : (fun z => ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • z) (e i) * Psi n z) =
        fun _ => 0 := by
      funext z
      rw [← Finset.sum_mul]
      have := hlap (x - R • z)
      simp only [lap] at this
      rw [he, this, zero_mul]
    rw [this]
    simp
  · intro i _
    have hD : Continuous fun z : E n => fderiv ℝ (fun y => fderiv ℝ u y (e i)) (x - R • z) (e i) :=
      ((hD_cont i).comp haff_cont).clm_apply continuous_const
    exact integrable_mul_of_right hD (Psi_continuous n) (Psi_hasCompactSupport n)

/-! ### Differentiation in the radius -/

/-- `F(R) = ∫ ρ(z) u(x - R z) dz`. -/
def F {n : ℕ} (u : E n → ℝ) (x : E n) (R : ℝ) : ℝ := ∫ z, kernel n z * u (x - R • z)

theorem F_hasDerivAt {n : ℕ} (u : E n → ℝ) (hu : ContDiff ℝ 2 u) (x : E n) (R₀ : ℝ) :
    HasDerivAt (F u x) (∫ z, kernel n z * fderiv ℝ u (x - R₀ • z) (-z)) R₀ := by
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (|R₀| + 1)).exists_bound_of_continuousOn
    hDc.continuousOn
  have hderiv : ∀ (z : E n) (R : ℝ), HasDerivAt (fun R => kernel n z * u (x - R • z))
      (kernel n z * fderiv ℝ u (x - R • z) (-z)) R := by
    intro z R
    have h1 : HasDerivAt (fun R : ℝ => x - R • z) (-z) R := by
      simpa using ((hasDerivAt_id R).smul_const z).const_sub x
    exact ((hud (x - R • z)).hasFDerivAt.comp_hasDerivAt R h1).const_mul (kernel n z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun z => kernel n z * C)
    (μ := (volume : Measure (E n))) (F := fun R z => kernel n z * u (x - R • z))
    (F' := fun R z => kernel n z * fderiv ℝ u (x - R • z) (-z))
    (ball_mem_nhds R₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun R =>
      (integrable_mul_of_left (kernel_continuous n) (kernel_hasCompactSupport n)
        (hu.continuous.comp (by fun_prop))).aestronglyMeasurable
  · exact integrable_mul_of_left (kernel_continuous n) (kernel_hasCompactSupport n)
      (hu.continuous.comp (by fun_prop))
  · exact (integrable_mul_of_left (kernel_continuous n) (kernel_hasCompactSupport n)
      ((hDc.comp (by fun_prop)).clm_apply (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun z R hR => ?_
    by_cases hz : kernel n z = 0
    · simp [hz]
    have hz1 : ‖z‖ ≤ 1 := by
      have := support_kernel_subset n hz
      rwa [mem_closedBall, dist_zero_right] at this
    have hR' : |R| ≤ |R₀| + 1 := by
      rw [mem_ball, Real.dist_eq] at hR
      have := abs_sub_abs_le_abs_sub R R₀
      linarith
    have hy : x - R • z ∈ closedBall x (|R₀| + 1) := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs]
      calc |R| * ‖z‖ ≤ |R| * 1 := by gcongr
        _ ≤ |R₀| + 1 := by linarith
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg n z)]
    refine mul_le_mul_of_nonneg_left ?_ (kernel_nonneg n z)
    calc ‖fderiv ℝ u (x - R • z) (-z)‖ ≤ ‖fderiv ℝ u (x - R • z)‖ * ‖-z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ u (x - R • z)‖ * 1 := by
          rw [norm_neg]; gcongr
      _ ≤ C := by rw [mul_one]; exact hC _ hy
  · exact (Integrable.mul_const ((kernel_continuous n).integrable_of_hasCompactSupport
      (kernel_hasCompactSupport n)) C)
  · exact Eventually.of_forall fun z R _ => hderiv z R

theorem F_hasDerivAt_zero {n : ℕ} (u : E n → ℝ) (hu : ContDiff ℝ 2 u)
    (hlap : ∀ x, lap u x = 0) (x : E n) (R : ℝ) : HasDerivAt (F u x) 0 R := by
  have := F_hasDerivAt u hu x R
  simp only [map_neg, mul_neg, integral_neg,
    integral_kernel_mul_fderiv_eq_zero u hu hlap x R, neg_zero] at this
  exact this

theorem F_eq {n : ℕ} (u : E n → ℝ) (hu : ContDiff ℝ 2 u)
    (hlap : ∀ x, lap u x = 0) (x : E n) (R : ℝ) : F u x R = u x := by
  have hc := is_const_of_deriv_eq_zero (fun R => (F_hasDerivAt_zero u hu hlap x R).differentiableAt)
    (fun R => (F_hasDerivAt_zero u hu hlap x R).deriv) R 0
  rw [hc, F]
  simp [integral_mul_const, integral_kernel]

/-- Change of variables `y = R z`. -/
theorem integral_rescaled_eq_F {n : ℕ} (u : E n → ℝ) (x : E n) {R : ℝ} (hR : 0 < R) :
    ∫ y, (R⁻¹ ^ n * kernel n (R⁻¹ • y)) * u (x - y) = F u x R := by
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (E n))
    (fun y => kernel n (R⁻¹ • y) * u (x - y)) R
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, finrank_euclideanSpace_fin] at h
  rw [F, h, abs_of_pos (by positivity), smul_eq_mul, inv_pow, ← integral_const_mul]
  congr 1; funext y; ring

/-! ### Main theorem -/

theorem exists_mean_value_kernel (n : ℕ) : ∃ ρ : E n → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    tsupport ρ ⊆ Metric.closedBall 0 1 ∧ (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧
    ∀ u : E n → ℝ, ContDiff ℝ 2 u → (∀ x, lap u x = 0) →
      ∀ R : ℝ, 0 < R → ∀ x, u x = ∫ y, (R⁻¹ ^ n * ρ (R⁻¹ • y)) * u (x - y) := by
  refine ⟨kernel n, kernel_contDiff n, kernel_hasCompactSupport n, tsupport_kernel_subset n,
    kernel_nonneg n, integral_kernel n, ?_⟩
  intro u hu hlap R hR x
  rw [integral_rescaled_eq_F u x hR, F_eq u hu hlap x R]

/-- Why the statement uses `∞` rather than `⊤`: with `⊤ = ω` (analytic) no such kernel exists
for `n ≥ 1`, since an analytic function vanishing outside the unit ball vanishes identically. -/
theorem not_exists_analytic_kernel {n : ℕ} (hn : 1 ≤ n) : ¬ ∃ ρ : E n → ℝ, ContDiff ℝ ⊤ ρ ∧
    tsupport ρ ⊆ Metric.closedBall 0 1 ∧ ∫ y, ρ y = 1 := by
  rintro ⟨ρ, hρ, hsupp, hint⟩
  have han : AnalyticOnNhd ℝ ρ univ := hρ.analyticOnNhd
  set z₀ : E n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (2 : ℝ)
  have hz₀ : z₀ ∉ closedBall (0 : E n) 1 := by
    simp [z₀, PiLp.norm_single]
  have hev : ρ =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz₀] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hsupp h))
  have h0 : EqOn ρ 0 univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) hev
  have : ρ = 0 := funext fun z => h0 (mem_univ z)
  simp [this] at hint

end

end HarmonicMV

#print axioms HarmonicMV.exists_mean_value_kernel
