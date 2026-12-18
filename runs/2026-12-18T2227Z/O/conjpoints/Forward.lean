import Closure.ConjPointsLib

/-!
# O143 forward bridge, reader B (work in progress, run 2026-12-18T2227Z)

Step 1: the reader-B metric of a frozen metric (`hOf`), with its chart components the frozen
`metricMatrix` (`comp_hOf`).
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

attribute [local instance] euclCharts euclCharts_isManifold

section Forward
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable (g : SmoothMetric M)

/-- The frozen inner product read on `EE` (non-dependent). -/
noncomputable def fform (q : M) (a b : EE) : ℝ := g.inner q (Lin.symm a) (Lin.symm b)

theorem fform_congr {q q' : M} {a a' b b' : EE} (hq : q = q') (ha : a = a') (hb : b = b') :
    fform g q a b = fform g q' a' b' := by subst hq ha hb; rfl

/-- The components of the reader-B form `fform g` in the chart at `x₀` are the frozen matrix. -/
theorem comp_fform (x₀ : M) {z : E3} (hz : z ∈ (chartAt E3 x₀).target) (i j : Fin 3) :
    ReaderB.Conj.comp (fun q => ((g.inner q).bilinearComp (Lin.symm : EE →L[ℝ] E3)
      (Lin.symm : EE →L[ℝ] E3) : EE →L[ℝ] EE →L[ℝ] ℝ)) x₀ (Lin z) i j =
      metricMatrix g (chartAt E3 x₀) z i j := by
  have hq : ((extChartAt 𝓘(ℝ, EE) x₀).symm (Lin z) : M) = (chartAt E3 x₀).symm z := by
    rw [extChartAt_symm_self x₀]; exact chartEE_symm x₀ z
  have key : ReaderB.Conj.comp (fun q => ((g.inner q).bilinearComp (Lin.symm : EE →L[ℝ] E3)
      (Lin.symm : EE →L[ℝ] E3) : EE →L[ℝ] EE →L[ℝ] ℝ)) x₀ (Lin z) i j =
      fform g ((chartAt E3 x₀).symm z) (Lin (Dc x₀ z (basisVector i)))
        (Lin (Dc x₀ z (basisVector j))) := by
    show fform g _ _ _ = _
    refine fform_congr g hq ?_ ?_
    · rw [← Lin_basis i, mfderiv_ext_eucl_symm x₀ hz]
    · rw [← Lin_basis j, mfderiv_ext_eucl_symm x₀ hz]
  rw [key]
  simp only [fform, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The reader-B metric of a frozen metric. -/
noncomputable def hOf : ReaderB.Conj.RMetric M where
  g q := ((g.inner q).bilinearComp (Lin.symm : EE →L[ℝ] E3) (Lin.symm : EE →L[ℝ] E3) :
    EE →L[ℝ] EE →L[ℝ] ℝ)
  symm q v w := by
    show g.inner q (Lin.symm v) (Lin.symm w) = g.inner q (Lin.symm w) (Lin.symm v)
    exact g.symm q _ _
  pos q v hv := by
    show 0 < g.inner q (Lin.symm v) (Lin.symm v)
    exact g.pos q _ (fun h => hv ((Lin.symm.map_eq_zero_iff).mp h))
  smooth x₀ i j := by
    rw [extChartAt_target_self (E := EE)]
    intro y hy
    have hz : Lin.symm y ∈ (chartAt E3 x₀).target := by
      have : y ∈ (chartAt E3 x₀ ≫ₕ Lh).target := hy
      rw [OpenPartialHomeomorph.trans_target] at this
      simpa [Lh] using this.2
    have hM := RiemannianCoordinates.matrix_smoothAt g (chart_mem_atlas E3 x₀) hz
    have hij : ContDiffAt ℝ ∞ (fun x => metricMatrix g (chartAt E3 x₀) x i j) (Lin.symm y) :=
      contDiffAt_pi.1 (contDiffAt_pi.1 hM i) j
    have h2 : ContDiffAt ℝ ∞ (fun y' => metricMatrix g (chartAt E3 x₀) (Lin.symm y') i j) y :=
      hij.comp y Lin.symm.contDiff.contDiffAt
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : IsOpen (chartAt EE x₀).target := (chartAt EE x₀).open_target
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    have hz' : Lin.symm y' ∈ (chartAt E3 x₀).target := by
      have : y' ∈ (chartAt E3 x₀ ≫ₕ Lh).target := hy'
      rw [OpenPartialHomeomorph.trans_target] at this
      simpa [Lh] using this.2
    have := comp_fform g x₀ hz' i j
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this

/-- The identity from the transported structure to the frozen one is smooth. -/
theorem contMDiff_id_EF : ContMDiff (𝓡 3) I3 ∞ (id : M → M) := by
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y => ?_⟩
  have e1 : ((extChartAt (𝓡 3) x).symm : EE → M) = (chartAt EE x).symm := extChartAt_symm_self x
  have e2 : ((extChartAt I3 y) : M → E3) = chartAt E3 y := extChartAt_self_coe y
  rw [e1, e2, extChartAt_target_self, extChartAt_source_self]
  have hT : ContDiffOn ℝ ∞ ((chartAt E3 y ∘ (chartAt E3 x).symm) ∘ Lin.symm)
      (Lin.symm ⁻¹' ((chartAt E3 x).symm ≫ₕ chartAt E3 y).source) :=
    (transition_contDiffOn (chart_mem_atlas E3 x) (chart_mem_atlas E3 y)).comp
      Lin.symm.contDiff.contDiffOn (fun _ h => h)
  refine hT.congr_mono (fun w _ => rfl) (fun w hw => ?_)
  have h1 : w ∈ (chartAt E3 x ≫ₕ Lh).target := hw.1
  rw [OpenPartialHomeomorph.trans_target] at h1
  have h1' : Lin.symm w ∈ (chartAt E3 x).target := by simpa [Lh] using h1.2
  have h2 : (chartAt E3 x).symm (Lin.symm w) ∈ (chartAt E3 y).source := hw.2
  simp only [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff]
  exact ⟨h1', h2⟩

theorem chartEE_coe (x₀ : M) : ((chartAt EE x₀ : OpenPartialHomeomorph M EE) : M → EE) =
    Lin ∘ chartAt E3 x₀ := rfl

theorem Gam_hOf (x₀ : M) {z : E3} (hz : z ∈ (chartAt E3 x₀).target) (k i j : Fin 3) :
    ReaderB.Conj.Gam (hOf g) x₀ (Lin z) k i j = christoffel g (chartAt E3 x₀) z k i j := by
  have hev : ∀ a b, (fun w => ReaderB.Conj.comp (hOf g).g x₀ w a b) =ᶠ[𝓝 (Lin z)]
      (fun x => metricMatrix g (chartAt E3 x₀) x a b) ∘ Lin.symm := by
    intro a b
    have hopen : IsOpen (chartAt EE x₀).target := (chartAt EE x₀).open_target
    filter_upwards [hopen.mem_nhds (chartEE_target hz)] with w hw
    have hw' : Lin.symm w ∈ (chartAt E3 x₀).target := by
      have : w ∈ (chartAt E3 x₀ ≫ₕ Lh).target := hw
      rw [OpenPartialHomeomorph.trans_target] at this
      simpa [Lh] using this.2
    have := comp_fform g x₀ hw' a b
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  have hdg : ∀ m a b, ReaderB.Conj.dg (hOf g) x₀ (Lin z) m a b =
      coordPartial (fun x => metricMatrix g (chartAt E3 x₀) x a b) z m := by
    intro m a b
    unfold ReaderB.Conj.dg coordPartial
    rw [(hev a b).fderiv_eq, Lin.symm.comp_right_fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [← Lin_basis m, ContinuousLinearEquiv.symm_apply_apply]
  have hM : ReaderB.Conj.comp (hOf g).g x₀ (Lin z) = metricMatrix g (chartAt E3 x₀) z := by
    ext a b
    have := (hev a b).eq_of_nhds
    simpa using this
  unfold ReaderB.Conj.Gam christoffel
  rw [hM]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dg_symm (h := hOf g) x₀ (Lin z) i j l, dg_symm (h := hOf g) x₀ (Lin z) j i l, hdg, hdg, hdg]

/-- A reader-B geodesic satisfies the frozen geodesic equation in the frozen chart at each point. -/
theorem frozen_geodesic_at {γ : ℝ → M} (hγ : ReaderB.Conj.IsGeodesic (hOf g) γ) (t₀ : ℝ) :
    alongDerivative g (chartAt E3 (γ t₀)) (chartAt E3 (γ t₀) ∘ γ)
      (deriv (chartAt E3 (γ t₀) ∘ γ)) t₀ = 0 := by
  obtain ⟨_, h⟩ := hγ
  obtain ⟨_, heq⟩ := h t₀
  set c := chartAt E3 (γ t₀)
  set f := c ∘ γ
  have hφ : (fun t => extChartAt ReaderB.Conj.I3 (γ t₀) (γ t)) = Lin ∘ f := by
    funext t
    show (extChartAt 𝓘(ℝ, EE) (γ t₀) : M → EE) (γ t) = _
    rw [extChartAt_self_coe]; rfl
  have hd1 : deriv (Lin ∘ f) = fun t => Lin (deriv f t) := by
    funext t
    simp only [deriv, Lin.comp_fderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  have hd2 : deriv (deriv (Lin ∘ f)) t₀ = Lin (deriv (deriv f) t₀) := by
    rw [hd1]
    have : (fun t => Lin (deriv f t)) = Lin ∘ deriv f := rfl
    rw [this]
    simp only [deriv, Lin.comp_fderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  have hz : c (γ t₀) ∈ c.target := c.map_source (mem_chart_source E3 (γ t₀))
  have hpt : extChartAt ReaderB.Conj.I3 (γ t₀) (γ t₀) = Lin (c (γ t₀)) := by
    exact congrFun hφ t₀
  funext k
  have hk := heq k
  rw [hφ, hd2, hd1, hpt] at hk
  simp only [Gam_hOf g (γ t₀) hz, Lin_apply] at hk
  simp only [alongDerivative, connectionTerm, Pi.add_apply, Pi.zero_apply]
  rw [hk]
  have : ∀ i j, christoffel g c (c (γ t₀)) k i j * deriv f t₀ i * deriv f t₀ j =
      christoffel g c (f t₀) k i j * deriv f t₀ i * deriv f t₀ j := fun _ _ => rfl
  simp only [neg_add_eq_zero]
  rfl

theorem chart_comp_contDiffAt {γ : ℝ → M} (hs : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ γ)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ atlas E3 M) {s : ℝ} (hse : γ s ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ γ) s := by
  have h1 : ContMDiffAt I3 I3 ∞ e (γ s) := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hse
  exact contMDiffAt_iff_contDiffAt.mp (h1.comp s (hs s))

theorem deriv_differentiableAt {f : ℝ → E3} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) :
    DifferentiableAt ℝ (deriv f) s := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_cast)
  have : ContDiffAt ℝ 1 (fun t => fderiv ℝ f t 1) s := hfd.clm_apply contDiffAt_const
  exact this.differentiableAt one_ne_zero

theorem velocity_eventually {γ : ℝ → M} (hs : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ γ)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ atlas E3 M) {s : ℝ} (hse : γ s ∈ e.source) :
    fieldCoordinates γ (RiemannianCoordinates.velocity γ) e =ᶠ[𝓝 s] deriv (e ∘ γ) := by
  have hopen : ∀ᶠ r in 𝓝 s, γ r ∈ e.source :=
    hs.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)
  filter_upwards [hopen] with r hr
  exact RiemannianCoordinates.velocity_coordinates (hs r) he hr

/-- **A reader-B geodesic (frozen-smooth) is a frozen geodesic on `ℝ`.** -/
theorem frozen_isGeodesicOn {γ : ℝ → M} (hγ : ReaderB.Conj.IsGeodesic (hOf g) γ)
    (hs : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ γ) : IsGeodesicOn g γ univ := by
  refine ⟨hs.contMDiffOn, fun d hd s _ hsd => ?_⟩
  set c := chartAt E3 (γ s)
  have hc : c ∈ atlas E3 M := chart_mem_atlas E3 (γ s)
  have hsc : γ s ∈ c.source := mem_chart_source E3 (γ s)
  have hdiff : DifferentiableAt ℝ (fieldCoordinates γ (RiemannianCoordinates.velocity γ) c) s :=
    (deriv_differentiableAt (chart_comp_contDiffAt hs hc hsc)).congr_of_eventuallyEq
      (velocity_eventually hs hc hsc)
  have hch := RiemannianCoordinates.field_along_change g hc hd (hs s) hdiff hsc hsd
  rw [RiemannianCoordinates.along_congr g d Filter.EventuallyEq.rfl (velocity_eventually hs hd hsd),
    RiemannianCoordinates.along_congr g c Filter.EventuallyEq.rfl (velocity_eventually hs hc hsc),
    frozen_geodesic_at g hγ s, map_zero] at hch
  exact hch

end Forward

end CPBridge
