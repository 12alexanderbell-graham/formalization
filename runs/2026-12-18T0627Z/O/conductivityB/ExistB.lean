import Closure.ConductivityCorA2

/-!
# O125: weak Dirichlet problems are solvable on bounded sets (run 2026-12-18T0627Z)

General tool, in reader A's notions (`ReaderA.IsH1`, `IsH10`, `energy`), for any bounded `Ω ⊆ ℝ³`:

* `poincare_test`: `∫_Ω φ² ≤ 4R² ∫_Ω ‖∇φ‖²` for test functions on `Ω ⊆ closedBall 0 R` (one integration by
  parts against the coordinate `x₀`, as in `runs/2026-12-03T2028Z/O/elasticity/Poincare.lean`).
* `exists_solution`: for a conductivity `c ≤ γ ≤ C` (`0 < c`) and any `G ∈ L²(Ω; ℝ³)` there is `w ∈ H¹₀(Ω)`
  with `∫_Ω γ (G + ∇w) · ∇φ = 0` for every `φ ∈ H¹₀(Ω)` (Lax–Milgram, `IsCoercive.continuousLinearEquivOfBilin`,
  on the closure of the test gradients in `L²(Ω; ℝ³)`; Poincaré turns a limit of test gradients into an `H¹₀`
  function).
* `goodOn_of_sameDtoN`: on a bounded `B`, `SameDtoN B γ γ'` and the bounds of `γ'` give `GlueA.GoodOn B γ γ'`
  (the `γ'` partner of a `γ` solution exists), which is what `GlueA.sameDtoN_of_glue` consumes.

Written for reader B's Corollary 1.2 (`ReaderB.reading_cor12`), whose hypothesis `Thm11At` gives equality of
the DN maps but not existence of solutions (adjudication 2026-12-12: "needs existence for the weak Dirichlet
problem (Lax–Milgram plus a Poincaré inequality on the reader's H¹₀)").
-/

namespace ExistB

open ReaderA GlueA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

/-- The first coordinate vector of `ℝ³`. -/
noncomputable def e0 : E 3 := EuclideanSpace.single 0 1

theorem abs_coord_le_norm (x : E 3) : |x 0| ≤ ‖x‖ := by
  have h : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have := sq_le_sq.1 h
  rwa [abs_norm] at this

/-! ## Poincaré -/

/-- Scalar Poincaré on the whole space, for smooth compactly supported `g` vanishing off `|x₀| ≤ R`. -/
theorem poincare_scalar {g : E 3 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {R : ℝ}
    (hR : ∀ x, g x ≠ 0 → |x 0| ≤ R) :
    ∫ x, g x * g x ≤ 4 * R ^ 2 * ∫ x, fderiv ℝ g x e0 * fderiv ℝ g x e0 := by
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x => (hg.differentiable (by simp)) x
  let p : E 3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ∀ x, p x = x 0 := fun x => rfl
  have hDp : ∀ x, fderiv ℝ (fun y => p y) x e0 = 1 := fun x => by
    rw [show (fun y => p y) = ⇑p from rfl, ContinuousLinearMap.fderiv]
    simp [p, e0]
  let k : E 3 → ℝ := fun x => g x * g x
  have hkd : ∀ x, HasFDerivAt k (g x • fderiv ℝ g x + g x • fderiv ℝ g x) x :=
    fun x => (hgd x).hasFDerivAt.mul (hgd x).hasFDerivAt
  have hDk : ∀ x, fderiv ℝ k x e0 = 2 * (g x * fderiv ℝ g x e0) := fun x => by
    rw [(hkd x).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hk : ContDiff ℝ ∞ k := hg.mul hg
  have hkc : HasCompactSupport k := hgc.mul_left
  have hcg := hg.continuous
  have hcD : Continuous fun x => fderiv ℝ g x e0 := continuous_fderiv_apply hg e0
  have hcDk : Continuous fun x => fderiv ℝ k x e0 := continuous_fderiv_apply hk e0
  have hDkc : HasCompactSupport fun x => fderiv ℝ k x e0 := hkc.fderiv_apply (𝕜 := ℝ) e0
  have hDgc : HasCompactSupport fun x => fderiv ℝ g x e0 := hgc.fderiv_apply (𝕜 := ℝ) e0
  have hibp : ∫ x, p x * fderiv ℝ k x e0 = -∫ x, fderiv ℝ (fun y => p y) x e0 * k x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · simp_rw [hDp, one_mul]
      exact hk.continuous.integrable_of_hasCompactSupport hkc
    · exact (p.continuous.mul hcDk).integrable_of_hasCompactSupport hDkc.mul_left
    · exact (p.continuous.mul hk.continuous).integrable_of_hasCompactSupport hkc.mul_left
    · exact fun x _ => p.differentiableAt
    · exact fun x _ => (hk.differentiable (by simp)) x
  have i1 : Integrable fun x => g x * g x :=
    (hcg.mul hcg).integrable_of_hasCompactSupport hgc.mul_left
  have i2 : Integrable fun x => fderiv ℝ g x e0 * fderiv ℝ g x e0 :=
    (hcD.mul hcD).integrable_of_hasCompactSupport hDgc.mul_left
  have i3 : Integrable fun x => -(p x * fderiv ℝ k x e0) :=
    ((p.continuous.mul hcDk).integrable_of_hasCompactSupport hDkc.mul_left).neg
  have e1 : ∫ x, g x * g x = ∫ x, -(p x * fderiv ℝ k x e0) := by
    rw [integral_neg, hibp, neg_neg]
    simp_rw [hDp, one_mul]
    rfl
  have hpt : ∀ x, -(p x * fderiv ℝ k x e0) ≤
      (1 / 2) * (g x * g x) + 2 * R ^ 2 * (fderiv ℝ g x e0 * fderiv ℝ g x e0) := by
    intro x
    rw [hDk, hp]
    set q := x 0
    set a := g x
    set b := fderiv ℝ g x e0
    have hR0 : 0 ≤ 2 * R ^ 2 * (b * b) := mul_nonneg (by positivity) (mul_self_nonneg b)
    by_cases hx : a = 0
    · rw [hx]; nlinarith
    · have hb : |q| ≤ R := hR x hx
      have hb2 : q ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
      have h1 : 0 ≤ (a + 2 * q * b) ^ 2 := sq_nonneg _
      have h2 : q ^ 2 * (b * b) ≤ R ^ 2 * (b * b) :=
        mul_le_mul_of_nonneg_right hb2 (mul_self_nonneg b)
      nlinarith
  have i12 : Integrable fun x =>
      1 / 2 * (g x * g x) + 2 * R ^ 2 * (fderiv ℝ g x e0 * fderiv ℝ g x e0) :=
    (i1.const_mul (1 / 2)).add (i2.const_mul (2 * R ^ 2))
  have hmono := integral_mono i3 i12 hpt
  rw [integral_add (i1.const_mul (1 / 2)) (i2.const_mul (2 * R ^ 2)), integral_const_mul,
    integral_const_mul, ← e1] at hmono
  linarith

/-- Poincaré for test functions on `Ω ⊆ closedBall 0 R`, as integrals over `Ω`. -/
theorem poincare_test {Ω : Set (E 3)} {R : ℝ} (hΩR : Ω ⊆ Metric.closedBall 0 R) {φ : E 3 → ℝ}
    (hφ : IsTestFn Ω φ) :
    ∫ x in Ω, ‖φ x‖ ^ 2 ≤ 4 * R ^ 2 * ∫ x in Ω, ‖gradient φ x‖ ^ 2 := by
  have hR : ∀ x, φ x ≠ 0 → |x 0| ≤ R := by
    intro x hx
    have hxΩ : x ∈ Ω := by
      by_contra h; exact hx (test_zero_outside hφ h)
    have := hΩR hxΩ
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (abs_coord_le_norm x).trans this
  have hP := poincare_scalar hφ.1 hφ.2.1 hR
  have z1 : ∀ x, x ∉ Ω → ‖φ x‖ ^ 2 = 0 := fun x hx => by
    rw [test_zero_outside hφ hx, norm_zero]; norm_num
  have z2 : ∀ x, x ∉ Ω → ‖gradient φ x‖ ^ 2 = 0 := fun x hx => by
    rw [gradient_zero_outside hφ hx, norm_zero]; norm_num
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  have hcG := continuous_gradient hφ.1
  have hGc0 : HasCompactSupport (fun x => ‖gradient φ x‖) := (hasCompactSupport_gradient hφ.2.1).norm
  have hGc : HasCompactSupport (fun x => ‖gradient φ x‖ * ‖gradient φ x‖) := hGc0.mul_left
  have hcN : Continuous (fun x => ‖gradient φ x‖ * ‖gradient φ x‖) := hcG.norm.mul hcG.norm
  have iG' : Integrable (fun x => ‖gradient φ x‖ * ‖gradient φ x‖) := hcN.integrable_of_hasCompactSupport hGc
  have iG : Integrable fun x => ‖gradient φ x‖ ^ 2 := by
    simp_rw [sq]; exact iG'
  have hcD : Continuous fun x => fderiv ℝ φ x e0 := continuous_fderiv_apply hφ.1 e0
  have iD : Integrable fun x => fderiv ℝ φ x e0 * fderiv ℝ φ x e0 :=
    (hcD.mul hcD).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) e0).mul_left
  have hle : ∫ x, fderiv ℝ φ x e0 * fderiv ℝ φ x e0 ≤ ∫ x, ‖gradient φ x‖ ^ 2 := by
    refine integral_mono iD iG fun x => ?_
    have h1 : |fderiv ℝ φ x e0| ≤ ‖gradient φ x‖ := by
      rw [← inner_gradient]
      have := abs_real_inner_le_norm (gradient φ x) e0
      have he : ‖e0‖ = 1 := by
        rw [e0, EuclideanSpace.norm_single, norm_one]
      rwa [he, mul_one] at this
    have h2 := mul_self_le_mul_self (abs_nonneg _) h1
    rw [abs_mul_abs_self] at h2
    rw [sq]; exact h2
  have e : ∫ x, ‖φ x‖ ^ 2 = ∫ x, φ x * φ x := by
    congr 1; ext x; rw [Real.norm_eq_abs, sq_abs, sq]
  rw [e]
  calc ∫ x, φ x * φ x ≤ 4 * R ^ 2 * ∫ x, fderiv ℝ φ x e0 * fderiv ℝ φ x e0 := hP
    _ ≤ 4 * R ^ 2 * ∫ x, ‖gradient φ x‖ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)

/-- `‖f‖₂² = ∫ ‖f‖²` for `f ∈ L²`. -/
theorem toReal_eLpNorm_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f : α → F} (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂μ := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hI]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  norm_num

/-- Poincaré in `L²` norms. -/
theorem poincare_eLpNorm {Ω : Set (E 3)} {R : ℝ} (hR0 : 0 ≤ R) (hΩR : Ω ⊆ Metric.closedBall 0 R)
    {φ : E 3 → ℝ} (hφ : IsTestFn Ω φ) :
    (eLpNorm φ 2 (volume.restrict Ω)).toReal ≤
      2 * R * (eLpNorm (gradient φ) 2 (volume.restrict Ω)).toReal := by
  have h := poincare_test hΩR hφ
  rw [← toReal_eLpNorm_sq (memLp_test hφ _), ← toReal_eLpNorm_sq (memLp_gradient_test hφ _)] at h
  set a := (eLpNorm φ 2 (volume.restrict Ω)).toReal
  set b := (eLpNorm (gradient φ) 2 (volume.restrict Ω)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  by_contra hlt
  push Not at hlt
  have : (2 * R * b) ^ 2 < a ^ 2 := by
    have h0 : 0 ≤ 2 * R * b := by positivity
    nlinarith
  nlinarith

/-! ## Lax–Milgram on the closure of the test gradients -/

theorem laxMilgram_subspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (B : H →L[ℝ] H →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c) (hcoer : ∀ x ∈ K, c * ‖x‖ ^ 2 ≤ B x x)
    (ℓ : H →L[ℝ] ℝ) : ∃ w ∈ K, ∀ φ ∈ K, B w φ = ℓ φ := by
  haveI : CompleteSpace K := hK.completeSpace_coe
  let BK : K →L[ℝ] K →L[ℝ] ℝ := B.bilinearComp K.subtypeL K.subtypeL
  have hBK : IsCoercive BK := by
    refine ⟨c, hc, fun u => ?_⟩
    have h := hcoer u u.2
    have hn : ‖u‖ = ‖(u : H)‖ := rfl
    show c * ‖u‖ * ‖u‖ ≤ B u u
    rw [hn, mul_assoc, ← sq]
    exact h
  let r : K := (InnerProductSpace.toDual ℝ K).symm (ℓ.comp K.subtypeL)
  let w : K := hBK.continuousLinearEquivOfBilin.symm r
  refine ⟨w, w.2, fun φ hφ => ?_⟩
  have h1 := hBK.continuousLinearEquivOfBilin_apply w ⟨φ, hφ⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
  exact h1.symm

section LM

variable (Ω : Set (E 3))

/-- `L²(Ω; ℝ³)`. -/
abbrev V : Type := Lp (E 3) 2 (volume.restrict Ω)

theorem test_smul {U : Set (E 3)} (a : ℝ) {f : E 3 → ℝ} (hf : IsTestFn U f) :
    IsTestFn U (a • f) :=
  ⟨hf.1.const_smul a, hf.2.1.smul_left, (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩

/-- The `L²` classes of gradients of test functions. -/
noncomputable def gradSub : Submodule ℝ (V Ω) where
  carrier := {f | ∃ φ, IsTestFn Ω φ ∧ (f : E 3 → E 3) =ᵐ[volume.restrict Ω] gradient φ}
  add_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    refine ⟨φ + ψ, test_add hφ hψ, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x h1 h2 h3
    rw [h1, gradient_add_test hφ hψ, Pi.add_apply, Pi.add_apply, h2, h3]
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero (E 3) 2 (volume.restrict Ω)] with x hx
    rw [hx]
    simp [gradient]
  smul_mem' := by
    rintro a f ⟨φ, hφ, hf⟩
    refine ⟨a • φ, test_smul a hφ, ?_⟩
    filter_upwards [Lp.coeFn_smul a f, hf] with x h1 h2
    rw [h1, BallA.gradient_smul' a hφ.1, Pi.smul_apply, Pi.smul_apply, h2]

/-- Its closure. -/
noncomputable def gradK : Submodule ℝ (V Ω) := (gradSub Ω).topologicalClosure

theorem gradK_closed : IsClosed (gradK Ω : Set (V Ω)) :=
  Submodule.isClosed_topologicalClosure _

end LM

variable {Ω : Set (E 3)} {c C : ℝ} {γ : E 3 → ℝ}

theorem abs_le_of_cond (hc : 0 < c) (hγ : IsConductivity Ω c C γ) :
    ∀ᵐ x ∂(volume.restrict Ω), |γ x| ≤ C := by
  filter_upwards [hγ.2] with x hx
  rw [abs_of_pos (hc.trans_le hx.1)]
  exact hx.2

/-- The energy form of two `L²` classes. -/
noncomputable def en (γ : E 3 → ℝ) (f g : V Ω) : ℝ :=
  ∫ x in Ω, γ x * inner ℝ ((f : E 3 → E 3) x) ((g : E 3 → E 3) x)

theorem en_add_left (hγ : IsConductivity Ω c C γ) (f f' g : V Ω) :
    en γ (f + f') g = en γ f g + en γ f' g := by
  unfold en
  rw [← integral_add (integrable_energy hγ (Lp.memLp f) (Lp.memLp g))
    (integrable_energy hγ (Lp.memLp f') (Lp.memLp g))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f f'] with x hx
  rw [hx, Pi.add_apply, inner_add_left, mul_add]

theorem en_add_right (hγ : IsConductivity Ω c C γ) (f g g' : V Ω) :
    en γ f (g + g') = en γ f g + en γ f g' := by
  unfold en
  rw [← integral_add (integrable_energy hγ (Lp.memLp f) (Lp.memLp g))
    (integrable_energy hγ (Lp.memLp f) (Lp.memLp g'))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g g'] with x hx
  rw [hx, Pi.add_apply, inner_add_right, mul_add]

theorem en_smul_left (a : ℝ) (f g : V Ω) : en γ (a • f) g = a • en γ f g := by
  unfold en
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_left]
  ring

theorem en_smul_right (a : ℝ) (f g : V Ω) : en γ f (a • g) = a • en γ f g := by
  unfold en
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a g] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_right]
  ring

theorem norm_Lp_eq (f : V Ω) :
    ‖f‖ = (eLpNorm (fun x => ‖(f : E 3 → E 3) x‖) 2 (volume.restrict Ω)).toReal := by
  rw [Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

theorem en_bound (hc : 0 < c) (hcC : c ≤ C) (hγ : IsConductivity Ω c C γ) (f g : V Ω) :
    ‖en γ f g‖ ≤ C * ‖f‖ * ‖g‖ := by
  have hf := (Lp.memLp f).norm
  have hg := (Lp.memLp g).norm
  have hCS := abs_integral_mul_le hf hg
  rw [← norm_Lp_eq, ← norm_Lp_eq] at hCS
  have hC0 : 0 ≤ C := hc.le.trans hcC
  unfold en
  rw [Real.norm_eq_abs]
  calc |∫ x in Ω, γ x * inner ℝ ((f : E 3 → E 3) x) ((g : E 3 → E 3) x)|
      ≤ ∫ x in Ω, C * (‖(f : E 3 → E 3) x‖ * ‖(g : E 3 → E 3) x‖) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
        · exact (integrable_energy hγ (Lp.memLp f) (Lp.memLp g)).abs
        · exact (hf.integrable_mul hg).const_mul C
        · filter_upwards [abs_le_of_cond hc hγ] with x hx
          rw [abs_mul]
          exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hC0
    _ = C * ∫ x in Ω, ‖(f : E 3 → E 3) x‖ * ‖(g : E 3 → E 3) x‖ := integral_const_mul _ _
    _ ≤ C * (‖f‖ * ‖g‖) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCS) hC0
    _ = C * ‖f‖ * ‖g‖ := by ring

end ExistB
