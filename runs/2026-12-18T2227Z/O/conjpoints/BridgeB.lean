import OAI.Geometry.ConjugatePoints.ThreeManifold
import Readings.conjpoints

/-!
# O143 (OpenAI `ConjugatePoints`, scope document 358): reader B's nonpositive-curvature bridge

Run 2026-12-18T2227Z. Proves `BridgeB_nonpos` of `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`
(open since 2026-12-03, "Mathlib has no gluing lemma from chart data to a `ContMDiff` hom-bundle section"):
a reader-B metric (`ReaderB.Conj.RMetric`, intrinsic bilinear forms with `C^∞` components in the charts
`extChartAt`) of nonpositive curvature, on the frozen manifold with the transported atlas `euclCharts`,
gives a frozen `SmoothMetric` with `NonpositiveSectionalCurvature`.

General tools here (for any manifold modelled on `Fin 3 → ℝ`, against OpenAI's library): `gMetric` (glue a
`SmoothMetric` from intrinsic positive forms with `C^∞` chart matrices), `mfderiv_chart_symm`,
`bounded_of_pos`. Tools: OpenAI's library (`MetricConstruction.modelMetric`, `pullback_inner_smoothAt`,
`RiemannianCoordinates.nonpositiveAt_of_chart`: tensoriality of the curvature sign) and Mathlib
(bump functions, `mfderiv` of chart inverses). This file imports the library, not the comparator
challenge (same declaration names); the transport definitions of the 2026-12-03 closure are copied
verbatim (§0).
-/

open scoped ContDiff Manifold Topology
open Set

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option synthInstance.maxHeartbeats 200000

namespace CPBridge

open OAI.ThreeManifold

/-! ## 0. Transport (copied from `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`) -/

abbrev EE := EuclideanSpace ℝ (Fin 3)

noncomputable def Lin : E3 ≃L[ℝ] EE := (EuclideanSpace.equiv (Fin 3) ℝ).symm

noncomputable def Lh : OpenPartialHomeomorph E3 EE := Lin.toHomeomorph.toOpenPartialHomeomorph

@[reducible] noncomputable def euclCharts (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] :
    ChartedSpace EE M where
  atlas := (fun c => c ≫ₕ Lh) '' atlas E3 M
  chartAt x := chartAt E3 x ≫ₕ Lh
  mem_chart_source x := by simp [Lh]
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

section Transport
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

theorem transition_contDiffOn [IsManifold I3 ∞ M] {c d : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) (hd : d ∈ atlas E3 M) :
    ContDiffOn ℝ ∞ (c.symm ≫ₕ d) (c.symm ≫ₕ d).source := by
  have hcd : c.symm ≫ₕ d ∈ contDiffGroupoid ∞ I3 := HasGroupoid.compatible hc hd
  have := (mem_groupoid_of_pregroupoid.mp hcd).1
  simpa [contDiffPregroupoid] using this

theorem mem_Lh_trans_source (c d : OpenPartialHomeomorph M E3) (y : EE) :
    y ∈ ((c ≫ₕ Lh).symm ≫ₕ (d ≫ₕ Lh)).source ↔
      Lin.symm y ∈ c.target ∧ c.symm (Lin.symm y) ∈ d.source := by
  simp [Lh, Lin, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target]

theorem euclCharts_isManifold [IsManifold I3 ∞ M] :
    @IsManifold ℝ _ EE _ _ EE _ (𝓡 3) ∞ M _ (euclCharts M) := by
  letI := euclCharts M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  have h2 : ContDiffOn ℝ ∞ (Lin ∘ (d ∘ c.symm) ∘ Lin.symm)
      (Lin.symm ⁻¹' (c.symm ≫ₕ d).source) :=
    Lin.contDiff.comp_contDiffOn ((transition_contDiffOn hc hd).comp
      Lin.symm.contDiff.contDiffOn (fun x hx => hx))
  refine h2.congr_mono (fun y _ => ?_) (fun y hy => ?_)
  · rfl
  · have hy' : y ∈ ((c ≫ₕ Lh).symm ≫ₕ (d ≫ₕ Lh)).source := by simpa using hy.1
    rw [mem_Lh_trans_source] at hy'
    simpa [OpenPartialHomeomorph.trans_source] using hy'

end Transport

/-! ## 1. `mfderiv` of a chart inverse is the derivative of a transition map -/

theorem mfderiv_chart_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (x₀ : M) {y : E}
    (hy : y ∈ (chartAt E x₀).target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm y =
      fderiv ℝ (chartAt E ((chartAt E x₀).symm y) ∘ (chartAt E x₀).symm) y := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm y :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hy
  rw [mfderiv, if_pos hd]
  simp [writtenInExtChartAt, extChartAt, mfld_simps]
  rfl

theorem extChartAt_symm_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (x₀ : M) :
    ((extChartAt 𝓘(ℝ, E) x₀).symm : E → M) = (chartAt E x₀).symm := by
  rw [extChartAt_coe_symm]; rfl

theorem extChartAt_target_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (x₀ : M) :
    (extChartAt 𝓘(ℝ, E) x₀).target = (chartAt E x₀).target := by
  simp [extChartAt, mfld_simps]


/-! ## 2. Positive definite forms, chart identities -/

theorem bounded_of_pos {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ u, u ≠ 0 → 0 < B u u) :
    Bornology.IsVonNBounded ℝ {u | B u u < 1} := by
  rw [NormedSpace.isVonNBounded_iff']
  by_cases hV : (Metric.sphere (0 : V) 1).Nonempty
  · have hc : Continuous fun u : V => B u u := by fun_prop
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hV hc.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl; simp at hw
    have hm : 0 < B w w := hB w hw0
    refine ⟨1 + 1 / B w w, fun u hu => ?_⟩
    simp only [mem_setOf_eq] at hu
    by_cases hu0 : u = 0
    · subst hu0; simp only [norm_zero]; positivity
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hs : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := hmin hs
    simp only [mem_setOf_eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : B w w * ‖u‖ ^ 2 ≤ B u u := by
      have : ‖u‖⁻¹ * (‖u‖⁻¹ * B u u) = B u u / ‖u‖ ^ 2 := by field_simp
      rw [this, le_div_iff₀ (by positivity)] at h1
      exact h1
    have h3 : ‖u‖ ^ 2 < 1 / B w w := by
      rw [lt_div_iff₀ hm]; nlinarith
    by_cases h4 : ‖u‖ ≤ 1
    · have : 0 ≤ 1 / B w w := by positivity
      linarith
    · push Not at h4
      have : ‖u‖ ≤ ‖u‖ ^ 2 := by nlinarith
      linarith
  · refine ⟨0, fun u _ => ?_⟩
    by_contra h
    push Not at h
    apply hV
    exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, h.ne']⟩

theorem extChartAt_self_coe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (x₀ : M) :
    ((extChartAt 𝓘(ℝ, E) x₀) : M → E) = chartAt E x₀ := by
  rw [extChartAt_coe]; rfl

theorem extChartAt_source_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (x₀ : M) :
    (extChartAt 𝓘(ℝ, E) x₀).source = (chartAt E x₀).source := by
  simp [extChartAt, mfld_simps]

/-- The derivative of a chart inverse is invertible on the chart target. -/
theorem isInvertible_mfderiv_chart_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (x₀ : M) {z : E}
    (hz : z ∈ (chartAt E x₀).target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm z).IsInvertible := by
  have := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀)
    (by rwa [extChartAt_target_self])
  rwa [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, extChartAt_symm_self] at this

/-- `D(c⁻¹)(c y) ∘ D c (y) = id` on the chart source. -/
theorem mfderiv_chart_symm_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (x₀ : M) {y : M}
    (hy : y ∈ (chartAt E x₀).source) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) y v) = v := by
  have := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) (x := x₀)
    (by rwa [extChartAt_source_self])
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, extChartAt_symm_self,
    extChartAt_self_coe] at this
  exact congrArg (fun L : E →L[ℝ] E => L v) this

/-! ## 3. A frozen `SmoothMetric` from intrinsic forms with smooth chart components -/

section Glue
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable (gB : ∀ _ : M, EE →L[ℝ] EE →L[ℝ] ℝ)

/-- The frozen-side form: `gB` with both arguments mapped by `Lin`. -/
noncomputable def ginner (p : M) : TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  (gB p).bilinearComp (Lin : E3 →L[ℝ] EE) (Lin : E3 →L[ℝ] EE)

/-- Derivative of the frozen chart inverse. -/
noncomputable abbrev Dc (x₀ : M) (z : E3) : E3 →L[ℝ] E3 :=
  mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (chartAt E3 x₀).symm z

/-- The form in the chart at `x₀`, as a function of the coordinate point. -/
noncomputable def Qc (x₀ : M) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (gB ((chartAt E3 x₀).symm z)).bilinearComp ((Lin : E3 →L[ℝ] EE).comp (Dc x₀ z))
    ((Lin : E3 →L[ℝ] EE).comp (Dc x₀ z))

/-- Its matrix entries. -/
noncomputable def Qm (x₀ : M) (z : E3) (i j : Fin 3) : ℝ := Qc gB x₀ z (basisVector i) (basisVector j)

theorem sum_basis (u : E3) : u = ∑ i, u i • basisVector i := by
  ext k; simp [basisVector, Pi.single_apply]

theorem Qc_apply (x₀ : M) (z : E3) (u v : E3) :
    Qc gB x₀ z u v = ∑ i, ∑ j, u i * v j * Qm gB x₀ z i j := by
  conv_lhs => rw [sum_basis u, sum_basis v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Qm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Qc_contDiffOn (x₀ : M)
    (hsm : ∀ i j, ContDiffOn ℝ ∞ (fun z => Qm gB x₀ z i j) (chartAt E3 x₀).target) :
    ContDiffOn ℝ ∞ (Qc gB x₀) (chartAt E3 x₀).target := by
  rw [contDiffOn_clm_apply]; intro u
  rw [contDiffOn_clm_apply]; intro v
  simp only [Qc_apply]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => contDiffOn_const.mul (hsm i j)

variable {gB}

theorem Qc_pos (hpos : ∀ p (w : EE), w ≠ 0 → 0 < gB p w w) (x₀ : M) {z : E3}
    (hz : z ∈ (chartAt E3 x₀).target) (u : E3) (hu : u ≠ 0) : 0 < Qc gB x₀ z u u := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_chart_symm (E := E3) x₀ hz
  apply hpos
  intro h0
  apply hu
  have h1 : Dc x₀ z u = 0 := by
    have : Lin (Dc x₀ z u) = 0 := h0
    simpa using this
  rw [Dc, ← he] at h1
  exact (e.map_eq_zero_iff).mp h1

theorem Qc_symm (hsymm : ∀ p (v w : EE), gB p v w = gB p w v) (x₀ : M) (z u v : E3) :
    Qc gB x₀ z u v = Qc gB x₀ z v u := hsymm _ _ _

end Glue

/-- Instance search does not find this one at the pin (nested `→L`); supplied by hand. -/
noncomputable instance instBSMulBilin : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
  @NormedSpace.toIsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) _ _ _

theorem zero_smul_bilin (A : E3 →L[ℝ] E3 →L[ℝ] ℝ) : (0 : ℝ) • A = 0 := by ext; simp

theorem add_zero_bilin (A : E3 →L[ℝ] E3 →L[ℝ] ℝ) : A + 0 = A := by ext; simp

section Smooth
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable {gB : ∀ _ : M, EE →L[ℝ] EE →L[ℝ] ℝ}

theorem exists_bump (x : M) : ∃ ψ : ContDiffBump (chartAt E3 x x),
    Metric.closedBall (chartAt E3 x x) ψ.rOut ⊆ (chartAt E3 x).target := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (chartAt E3 x).open_target _ (mem_chart_target E3 x)
  refine ⟨⟨ε / 4, ε / 2, by positivity, by linarith⟩, ?_⟩
  exact (Metric.closedBall_subset_ball (by simp only; linarith)).trans hball

variable (gB) in
/-- Global smooth extension of the chart form near `chartAt x x` (bump `ψ`, Euclidean form outside). -/
noncomputable def qext (x : M) (ψ : ContDiffBump (chartAt E3 x x)) (z : E3) :
    E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ψ z • Qc gB x z + (1 - ψ z) • MetricConstruction.piBilin

theorem qext_contDiff (x : M)
    (hsm : ∀ i j, ContDiffOn ℝ ∞ (fun z => Qm gB x z i j) (chartAt E3 x).target)
    (ψ : ContDiffBump (chartAt E3 x x))
    (hψ : Metric.closedBall (chartAt E3 x x) ψ.rOut ⊆ (chartAt E3 x).target) :
    ContDiff ℝ ∞ (qext gB x ψ) := by
  have h1 : ContDiff ℝ ∞ (fun z => ψ z • Qc gB x z) := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ (chartAt E3 x).target
    · exact ψ.contDiffAt.smul
        ((Qc_contDiffOn gB x hsm).contDiffAt ((chartAt E3 x).open_target.mem_nhds hz))
    · have hnot : z ∉ tsupport ψ := by
        rw [ψ.tsupport_eq]; exact fun h => hz (hψ h)
      have h0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      apply (contDiffAt_const (c := (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [h0] with w hw
      have : ψ w = 0 := hw
      rw [this, zero_smul_bilin]
  exact h1.add ((contDiff_const.sub ψ.contDiff).smul contDiff_const)

theorem qext_pos (hpos : ∀ p (w : EE), w ≠ 0 → 0 < gB p w w) (x : M)
    (ψ : ContDiffBump (chartAt E3 x x))
    (hψ : Metric.closedBall (chartAt E3 x x) ψ.rOut ⊆ (chartAt E3 x).target)
    (z u : E3) (hu : u ≠ 0) : 0 < qext gB x ψ z u u := by
  simp only [qext, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hp := MetricConstruction.piBilin_pos u hu
  have h0 : 0 ≤ ψ z := ψ.nonneg
  have h1 : ψ z ≤ 1 := ψ.le_one
  by_cases hψ0 : ψ z = 0
  · rw [hψ0]; simpa using hp
  · have hzb : z ∈ (chartAt E3 x).target := by
      apply hψ
      have : z ∈ Function.support ψ := hψ0
      rw [ψ.support_eq] at this
      exact Metric.ball_subset_closedBall this
    have hQ := Qc_pos hpos x hzb u hu
    have hpos' : 0 < ψ z := lt_of_le_of_ne h0 (Ne.symm hψ0)
    have := mul_pos hpos' hQ
    have : 0 ≤ (1 - ψ z) * MetricConstruction.piBilin u u := mul_nonneg (by linarith) hp.le
    linarith

theorem qext_symm (hsymm : ∀ p (v w : EE), gB p v w = gB p w v) (x : M)
    (ψ : ContDiffBump (chartAt E3 x x)) (z u v : E3) : qext gB x ψ z u v = qext gB x ψ z v u := by
  simp only [qext, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Qc_symm hsymm x z u v, MetricConstruction.piBilin_symm u v]

variable (gB) in
/-- **The frozen metric glued from `gB`.** -/
noncomputable def gMetric (hsymm : ∀ p (v w : EE), gB p v w = gB p w v)
    (hpos : ∀ p (w : EE), w ≠ 0 → 0 < gB p w w)
    (hsm : ∀ x₀ i j, ContDiffOn ℝ ∞ (fun z => Qm gB x₀ z i j) (chartAt E3 x₀).target) :
    SmoothMetric M where
  inner := ginner gB
  symm p v w := hsymm p _ _
  pos p v hv := hpos p _ (fun h => hv ((Lin.map_eq_zero_iff).mp h))
  isVonNBounded p := bounded_of_pos (V := E3) (ginner gB p)
    fun u hu => hpos p _ (fun h => hu ((Lin.map_eq_zero_iff).mp h))
  contMDiff := fun x => by
    obtain ⟨ψ, hψ⟩ := exists_bump (M := M) x
    let G : MetricConstruction.Metric E3 := MetricConstruction.modelMetric (qext gB x ψ)
      (qext_contDiff x (hsm x) ψ hψ) (qext_symm hsymm x ψ) (qext_pos hpos x ψ hψ)
      (fun z => bounded_of_pos _ (qext_pos hpos x ψ hψ z))
    have hc : ContMDiffAt I3 I3 ∞ (chartAt E3 x) x := by
      have := contMDiffAt_extChartAt (I := I3) (n := ∞) (x := x)
      rwa [extChartAt_self_coe] at this
    refine (MetricConstruction.pullback_inner_smoothAt G hc).congr_of_eventuallyEq ?_
    have hU : ∀ᶠ y in 𝓝 x, y ∈ (chartAt E3 x).source ∧
        chartAt E3 x y ∈ Metric.ball (chartAt E3 x x) ψ.rIn := by
      have h1 := (chartAt E3 x).open_source.mem_nhds (mem_chart_source E3 x)
      have h2 := (chartAt E3 x).continuousAt (mem_chart_source E3 x)
        (Metric.ball_mem_nhds (chartAt E3 x x) ψ.rIn_pos)
      filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
    filter_upwards [hU] with y ⟨hy1, hy2⟩
    have hone : ψ (chartAt E3 x y) = 1 := ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy2)
    congr 1
    ext u v
    simp only [MetricConstruction.pullInner, MetricConstruction.pullBilin]
    show ginner gB y u v = qext gB x ψ (chartAt E3 x y) _ _
    have hq : qext gB x ψ (chartAt E3 x y) = Qc gB x (chartAt E3 x y) := by
      simp only [qext, hone, one_smul, sub_self, zero_smul_bilin]
      exact add_zero_bilin _
    rw [hq]
    simp only [Qc, ginner, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply]
    erw [mfderiv_chart_symm_comp (E := E3) x hy1 u, mfderiv_chart_symm_comp (E := E3) x hy1 v,
      (chartAt E3 x).left_inv hy1]
    rfl

theorem gMetric_inner (hsymm : ∀ p (v w : EE), gB p v w = gB p w v)
    (hpos : ∀ p (w : EE), w ≠ 0 → 0 < gB p w w)
    (hsm : ∀ x₀ i j, ContDiffOn ℝ ∞ (fun z => Qm gB x₀ z i j) (chartAt E3 x₀).target)
    (p : M) (u v : E3) : (gMetric gB hsymm hpos hsm).inner p u v = gB p (Lin u) (Lin v) := rfl

end Smooth

section Main
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]

/-- **F1'**: the reader's coordinate vectors are the frozen ones mapped by `Lin`. -/
theorem mfderiv_eucl_symm (x₀ : M) {z : E3} (hz : z ∈ (chartAt E3 x₀).target) (v : E3) :
    letI := euclCharts M
    haveI := euclCharts_isManifold (M := M)
    mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) (chartAt EE x₀).symm (Lin z) (Lin v) =
      Lin (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (chartAt E3 x₀).symm z v) := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  have hzE : Lin z ∈ (chartAt EE x₀).target := by
    show Lin z ∈ (chartAt E3 x₀ ≫ₕ Lh).target
    rw [OpenPartialHomeomorph.trans_target]
    simpa [Lh] using hz
  rw [mfderiv_chart_symm x₀ hzE, mfderiv_chart_symm (E := E3) x₀ hz]
  have hq : (chartAt EE x₀).symm (Lin z) = (chartAt E3 x₀).symm z := by
    show (chartAt E3 x₀ ≫ₕ Lh).symm (Lin z) = _
    simp [Lh]
  rw [hq]
  have hf : (chartAt EE ((chartAt E3 x₀).symm z) ∘ (chartAt EE x₀).symm) =
      (Lin ∘ (chartAt E3 ((chartAt E3 x₀).symm z) ∘ (chartAt E3 x₀).symm)) ∘ Lin.symm := rfl
  have key : ∀ (A : E3 →L[ℝ] E3), ((Lin.toContinuousLinearMap.comp A).comp
      Lin.symm.toContinuousLinearMap) (Lin v) = Lin (A v) := fun A => by simp
  rw [hf, Lin.symm.comp_right_fderiv, Lin.comp_fderiv]
  exact key _

end Main

end CPBridge
