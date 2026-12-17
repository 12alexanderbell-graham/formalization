import Closure.ConductivityCorC

/-!
# O125, reader C, Corollary 1.2, part 2: reader C's notions from reader A's (run 2026-12-17T2027Z)

On any open `Ω ⊆ ℝ³` and for bounded measurable conductivities, reader A's `SameDtoN` implies reader C's `SameDN`
(`sameDN_of_sameDtoN`). The steps:

* reader C's coordinate weak gradient `g : R3 → Fin 3 → ℝ` is reader A's directional weak gradient `T g`
  (`isWeakGrad_of_C`: linearity in the direction, every term integrable as a product of `L²` functions);
* two `L²` weak gradients of one function agree a.e. on `Ω` (`coord_ae_eq`: Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), so reader C's `H¹₀` (whose sequence converges to *some*
  weak gradient) is reader A's `H¹₀` with the given one (`isH10_A_of_C`);
* reader C's weak solutions (tested against test functions) are reader A's (tested against `H¹₀`), by an `L²` limit
  (`isWeakSolution_A_of_C`; `γ g` is in `L²` because `γ` is bounded).

Then `closure_C_reading_cor1_2 : type_of% @ReaderC.reading_cor1_2` from `CorC.localized_open`.
-/

namespace CorC

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA
open scoped ENNReal ContDiff

/-- Reader C's coordinate vector, as a point of `R3`. -/
noncomputable def T (g : R3 → Fin 3 → ℝ) : R3 → R3 := fun x => WithLp.toLp 2 (g x)

theorem T_apply (g : R3 → Fin 3 → ℝ) (x : R3) (j : Fin 3) : T g x j = g x j := rfl

theorem T_sub (g g' : R3 → Fin 3 → ℝ) : T g - T g' = T (fun x j => g x j - g' x j) := by
  funext x; ext j; rfl

theorem memLp_T {μ : Measure R3} {g : R3 → Fin 3 → ℝ} (h : ∀ j, MemLp (fun x => g x j) 2 μ) :
    MemLp (T g) 2 μ :=
  memLp_of_components _ h

theorem memLp_coord {μ : Measure R3} {G : R3 → R3} (h : MemLp G 2 μ) (j : Fin 3) :
    MemLp (fun x => G x j) 2 μ :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp_memLp' h

theorem clm_eq_sum (L : R3 →L[ℝ] ℝ) (v : R3) :
    L v = ∑ j, v j * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

theorem inner_T_left (a : Fin 3 → ℝ) (v : R3) :
    inner ℝ (WithLp.toLp 2 a : R3) v = ∑ j, a j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [mul_comm]

theorem testC_of_A {Ω : Set R3} {φ : R3 → ℝ} (h : ReaderA.IsTestFn Ω φ) : ReaderC.IsTestFn Ω φ := h

theorem testA_of_C {Ω : Set R3} {φ : R3 → ℝ} (h : ReaderC.IsTestFn Ω φ) : ReaderA.IsTestFn Ω φ := h

/-! ## Weak gradients -/

theorem isWeakGrad_of_C {Ω : Set R3} {u : R3 → ℝ} {g : R3 → Fin 3 → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : ∀ j, MemLp (fun x => g x j) 2 (volume.restrict Ω))
    (h : ReaderC.HasWeakGrad Ω u g) : ReaderA.IsWeakGrad Ω u (T g) := by
  intro φ hφ v
  have e1 : (fun x => u x * fderiv ℝ φ x v) =
      fun x => ∑ j, v j * (u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    funext x
    rw [clm_eq_sum (fderiv ℝ φ x) v, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have e2 : (fun x => inner ℝ (T g x) v * φ x) = fun x => ∑ j, v j * (g x j * φ x) := by
    funext x
    rw [T, inner_T_left, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1, e2, integral_finset_sum, integral_finset_sum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, integral_const_mul]
    have := h φ (testC_of_A hφ) j
    simp only [ReaderC.gradOf] at this
    rw [this]
    ring
  · intro j _
    exact ((hg j).integrable_mul (memLp_test hφ _)).const_mul _
  · intro j _
    exact (hu.integrable_mul (memLp_fderiv_test hφ _ _)).const_mul _

theorem isH1_of_C {Ω : Set R3} {u : R3 → ℝ} {g : R3 → Fin 3 → ℝ} (h : ReaderC.IsH1Grad Ω u g) :
    ReaderA.IsH1 Ω u (T g) :=
  ⟨h.1, memLp_T h.2.1, isWeakGrad_of_C h.1 h.2.1 h.2.2⟩

theorem hasWeakGrad_sub {Ω : Set R3} {u₀ u₁ : R3 → ℝ} {g₀ g₁ : R3 → Fin 3 → ℝ}
    (h₀ : ReaderC.IsH1Grad Ω u₀ g₀) (h₁ : ReaderC.IsH1Grad Ω u₁ g₁) :
    ReaderC.IsH1Grad Ω (fun x => u₀ x - u₁ x) (fun x j => g₀ x j - g₁ x j) := by
  refine ⟨h₀.1.sub h₁.1, fun j => (h₀.2.1 j).sub (h₁.2.1 j), fun ψ hψ j => ?_⟩
  have i0 : Integrable (fun x => u₀ x * ReaderC.gradOf ψ x j) (volume.restrict Ω) :=
    h₀.1.integrable_mul (GlueA.memLp_fderiv_test (testA_of_C hψ) _ _)
  have i1 : Integrable (fun x => u₁ x * ReaderC.gradOf ψ x j) (volume.restrict Ω) :=
    h₁.1.integrable_mul (GlueA.memLp_fderiv_test (testA_of_C hψ) _ _)
  have k0 : Integrable (fun x => g₀ x j * ψ x) (volume.restrict Ω) :=
    (h₀.2.1 j).integrable_mul (GlueA.memLp_test (testA_of_C hψ) _)
  have k1 : Integrable (fun x => g₁ x j * ψ x) (volume.restrict Ω) :=
    (h₁.2.1 j).integrable_mul (GlueA.memLp_test (testA_of_C hψ) _)
  have a0 := h₀.2.2 ψ hψ j
  have a1 := h₁.2.2 ψ hψ j
  calc ∫ x in Ω, (u₀ x - u₁ x) * ReaderC.gradOf ψ x j
      = ∫ x in Ω, (u₀ x * ReaderC.gradOf ψ x j - u₁ x * ReaderC.gradOf ψ x j) := by
        congr 1; funext x; ring
    _ = (∫ x in Ω, u₀ x * ReaderC.gradOf ψ x j) - ∫ x in Ω, u₁ x * ReaderC.gradOf ψ x j :=
        integral_sub i0 i1
    _ = -((∫ x in Ω, g₀ x j * ψ x) - ∫ x in Ω, g₁ x j * ψ x) := by rw [a0, a1]; ring
    _ = -∫ x in Ω, (g₀ x j - g₁ x j) * ψ x := by
        rw [← integral_sub k0 k1]
        congr 2; funext x; ring

/-- Two `L²` weak gradients (reader C's coordinate form) of one `L²` function agree a.e. on an open set. -/
theorem coord_ae_eq {Ω : Set R3} (hΩ : IsOpen Ω) {u : R3 → ℝ} {g g' : R3 → Fin 3 → ℝ}
    (h : ReaderC.IsH1Grad Ω u g) (h' : ReaderC.IsH1Grad Ω u g') (j : Fin 3) :
    ∀ᵐ x ∂(volume.restrict Ω), g x j = g' x j := by
  set W : R3 → ℝ := fun x => g x j - g' x j
  have hW : MemLp W 2 (volume.restrict Ω) := (h.2.1 j).sub (h'.2.1 j)
  have hloc : LocallyIntegrableOn W Ω (volume.restrict Ω) :=
    (hW.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have key := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun ψ hψ hcs hsupp => by
    have hψC : ReaderC.IsTestFn Ω ψ := ⟨hψ, hcs, hsupp⟩
    have k0 : Integrable (fun x => g x j * ψ x) (volume.restrict Ω) :=
      (h.2.1 j).integrable_mul (GlueA.memLp_test (testA_of_C hψC) _)
    have k1 : Integrable (fun x => g' x j * ψ x) (volume.restrict Ω) :=
      (h'.2.1 j).integrable_mul (GlueA.memLp_test (testA_of_C hψC) _)
    have a0 := h.2.2 ψ hψC j
    have a1 := h'.2.2 ψ hψC j
    have e : (fun x => ψ x • W x) = fun x => g x j * ψ x - g' x j * ψ x := by
      funext x; simp only [W, smul_eq_mul]; ring
    rw [e, integral_sub k0 k1]
    linarith)
  filter_upwards [key, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  have := hx hxΩ
  simp only [W] at this
  linarith

/-! ## `L²` convergence from reader C's integral of squares -/

theorem tendsto_eLpNorm_of_integral_sq' {μ : Measure R3} {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → R3 → E} (hF : ∀ k, MemLp (F k) 2 μ)
    (h : Tendsto (fun k => ∫ x, ‖F k x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) 2 μ) atTop (𝓝 0) := by
  have e : ∀ k, eLpNorm (F k) 2 μ = ENNReal.ofReal ((∫ x, ‖F k x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) := by
    intro k
    rw [(hF k).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simp_rw [e]
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal (t ^ (2 : ℝ)⁻¹)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
  have := (hc.tendsto 0).comp h
  rwa [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at this

theorem tendsto_of_le_integral {μ : Measure R3} {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → R3 → E} (hF : ∀ k, MemLp (F k) 2 μ) {I : ℕ → R3 → ℝ} (hI : ∀ k, Integrable (I k) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ^ 2 ≤ I k x)
    (h : Tendsto (fun k => ∫ x, I k x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) 2 μ) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_integral_sq' hF ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => integral_nonneg (fun x => by positivity)) (fun k => ?_)
  exact integral_mono_of_nonneg (Eventually.of_forall (fun x => by positivity)) (hI k) (hle k)

/-- Reader C's `H¹₀` with a known `L²` weak gradient is reader A's `H¹₀` with that gradient. -/
theorem isH10_A_of_C {Ω : Set R3} (hΩ : IsOpen Ω) {w : R3 → ℝ} {g : R3 → Fin 3 → ℝ}
    (hg : ReaderC.IsH1Grad Ω w g) (h : ReaderC.IsH10 Ω w) : ReaderA.IsH10 Ω w (T g) := by
  obtain ⟨-, φ, gw, hφ, hgw, hlim⟩ := h
  have hae : ∀ j, ∀ᵐ x ∂(volume.restrict Ω), gw x j = g x j := fun j => coord_ae_eq hΩ hgw hg j
  have hφA : ∀ k, ReaderA.IsTestFn Ω (φ k) := fun k => testA_of_C (hφ k)
  set I : ℕ → R3 → ℝ := fun k x =>
    (φ k x - w x) ^ 2 + ∑ j, (ReaderC.gradOf (φ k) x j - gw x j) ^ 2 with hIdef
  have hI : ∀ k, Integrable (I k) (volume.restrict Ω) := by
    intro k
    refine (((GlueA.memLp_test (hφA k) _).sub hg.1).integrable_sq).add ?_
    refine integrable_finset_sum _ (fun j _ => ?_)
    exact ((GlueA.memLp_fderiv_test (hφA k) _ _).sub (hgw.2.1 j)).integrable_sq
  have hsumnn : ∀ k x, 0 ≤ ∑ j, (ReaderC.gradOf (φ k) x j - gw x j) ^ 2 :=
    fun k x => Finset.sum_nonneg (fun j _ => sq_nonneg _)
  refine ⟨isH1_of_C hg, φ, hφA, ?_, ?_⟩
  · refine tendsto_of_le_integral (fun k => (GlueA.memLp_test (hφA k) _).sub hg.1) hI
      (fun k => Eventually.of_forall (fun x => ?_)) hlim
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, hIdef]
    linarith [hsumnn k x]
  · refine tendsto_of_le_integral
      (fun k => (GlueA.memLp_gradient_test (hφA k) _).sub (memLp_T hg.2.1)) hI
      (fun k => ?_) hlim
    filter_upwards [ae_all_iff.2 hae] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hIdef]
    have e : ∀ j, ‖(gradient (φ k) - T g) x j‖ ^ 2 = (ReaderC.gradOf (φ k) x j - gw x j) ^ 2 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs, hx j]
      simp only [Pi.sub_apply, PiLp.sub_apply, T_apply, ConductivityClosure.gradient_apply, ReaderC.gradOf]
    simp only [e]
    linarith [sq_nonneg (φ k x - w x)]

/-! ## Weak solutions -/

theorem isWeakSolution_A_of_C {Ω : Set R3} {γ : R3 → ℝ} (hγm : Measurable γ) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume.restrict Ω), |γ x| ≤ C) {u : R3 → ℝ} {g : R3 → Fin 3 → ℝ}
    (h : ReaderC.IsWeakSol γ Ω u g) : ReaderA.IsWeakSolution Ω γ u (T g) := by
  refine ⟨isH1_of_C h.1, fun φ Gφ hφ => ?_⟩
  obtain ⟨⟨-, hGφ, -⟩, ψ, hψ, -, hl⟩ := hφ
  have hH : ∀ j, MemLp (fun x => γ x * g x j) 2 (volume.restrict Ω) := by
    intro j
    refine MemLp.of_le_mul (c := C) (h.1.2.1 j)
      (hγm.aestronglyMeasurable.mul (h.1.2.1 j).aestronglyMeasurable) ?_
    filter_upwards [hC] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hcomp : ∀ j, Tendsto (fun k => eLpNorm ((fun x => gradient (ψ k) x j) - fun x => Gφ x j) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun k => bot_le)
      (fun k => ?_)
    have hx : ∀ x, ‖((fun x => gradient (ψ k) x j) - fun x => Gφ x j) x‖ ≤
        ‖(gradient (ψ k) - Gφ) x‖ := by
      intro x
      simp only [Pi.sub_apply]
      rw [← PiLp.sub_apply]
      exact PiLp.norm_apply_le _ j
    first
      | exact eLpNorm_mono hx
      | exact eLpNorm_mono (((memLp_coord (GlueA.memLp_gradient_test (hψ k) _) j).sub
          (memLp_coord hGφ j)).aestronglyMeasurable) hx
  have lim : Tendsto (fun k => ∑ j, ∫ x in Ω, gradient (ψ k) x j * (γ x * g x j)) atTop
      (𝓝 (∑ j, ∫ x in Ω, Gφ x j * (γ x * g x j))) :=
    tendsto_finset_sum _ (fun j _ => tendsto_integral_mul
      (fun k => memLp_coord (GlueA.memLp_gradient_test (hψ k) _) j) (memLp_coord hGφ j) (hH j) (hcomp j))
  have zero : ∀ k, ∑ j, ∫ x in Ω, gradient (ψ k) x j * (γ x * g x j) = 0 := by
    intro k
    rw [← integral_finset_sum (f := fun j x => gradient (ψ k) x j * (γ x * g x j)) Finset.univ
      (fun j _ => (memLp_coord (GlueA.memLp_gradient_test (hψ k) _) j).integrable_mul (hH j))]
    rw [← h.2 (ψ k) (testC_of_A (hψ k))]
    congr 1; funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ConductivityClosure.gradient_apply]
    simp only [ReaderC.gradOf]
    ring
  have hlim0 : ∑ j, ∫ x in Ω, Gφ x j * (γ x * g x j) = 0 := by
    simp only [zero] at lim
    exact (tendsto_nhds_unique lim tendsto_const_nhds)
  rw [ReaderA.energy, ← hlim0, ← integral_finset_sum (f := fun j x => Gφ x j * (γ x * g x j))
    Finset.univ (fun j _ => (memLp_coord hGφ j).integrable_mul (hH j))]
  congr 1; funext x
  rw [T, inner_T_left, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-! ## The translation and Corollary 1.2 for reader C -/

theorem sameDN_of_sameDtoN {Ω : Set R3} (hΩ : IsOpen Ω) {γ₀ γ₁ : R3 → ℝ} (hm₀ : Measurable γ₀)
    (hm₁ : Measurable γ₁) {C : ℝ} (hC₀ : ∀ᵐ x ∂(volume.restrict Ω), |γ₀ x| ≤ C)
    (hC₁ : ∀ᵐ x ∂(volume.restrict Ω), |γ₁ x| ≤ C) (h : ReaderA.SameDtoN Ω γ₀ γ₁) :
    ReaderC.SameDN Ω γ₀ γ₁ := by
  intro u₀ u₁ g₀ g₁ hs₀ hs₁ hd v gv hv
  have hd' : ReaderA.IsH10 Ω (u₀ - u₁) (T g₀ - T g₁) := by
    rw [T_sub]
    exact isH10_A_of_C hΩ (hasWeakGrad_sub hs₀.1 hs₁.1) hd
  have key := h u₀ (T g₀) u₁ (T g₁) (isWeakSolution_A_of_C hm₀ hC₀ hs₀)
    (isWeakSolution_A_of_C hm₁ hC₁ hs₁) hd' v (T gv) (isH1_of_C hv)
  simp only [ReaderA.energy, T, inner_toLp_sum] at key
  exact key

theorem closure_C_reading_cor1_2 : type_of% @ReaderC.reading_cor1_2 := by
  intro Ω hΩ m _ z ρ hρ hdisj hcl
  obtain ⟨c, C, hc, hcC, H⟩ := localized_open
  obtain ⟨γ, hγm, hcond, hout, hS, hpos⟩ :=
    H Ω hΩ.1 m z ρ hρ hdisj (fun i => subset_closure.trans (hcl i))
  have habs : ∀ ε, ∀ᵐ x ∂(volume.restrict Ω), |γ ε x| ≤ C := by
    intro ε
    filter_upwards [(hcond ε).2] with x hx
    exact abs_le.2 ⟨by linarith [hx.1, hx.2], hx.2⟩
  refine ⟨c, C, hc, hcC.le, γ, ?_, fun ε => ⟨⟨hγm ε, (hcond ε).2⟩, fun x _ hx => hout ε x hx⟩,
    hpos, fun ε ε' => sameDN_of_sameDtoN hΩ.1 (hγm ε) (hγm ε') (habs ε) (habs ε') (hS ε ε')⟩
  intro ε ε' he
  by_contra hne
  have := hpos ε ε' hne
  simp [he] at this

end CorC
