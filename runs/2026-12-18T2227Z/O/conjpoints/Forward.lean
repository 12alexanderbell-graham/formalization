import Closure.ConjPointsLib
import Closure.CPMixed

/-!
# O143 forward bridge, reader B: `BridgeB_noConj` proved (run 2026-12-18T2227Z)

A frozen metric without conjugate points gives a reader-B metric without conjugate points.
(1) `hOf`: the reader-B metric of a frozen metric; its chart components are the frozen
`metricMatrix` (`comp_fform`), smooth by the library's `matrix_smoothAt`. (2) `frozen_isGeodesicOn`:
a reader-B geodesic (equation in the chart at each point, Christoffel symbols `Gam_hOf`) is a frozen
geodesic on `ℝ`, through the library's change of chart `field_along_change`. (3) `frozen_jacobi`:
the variation field `t ↦ ∂ₛ H s t` of a family of frozen geodesics is a frozen Jacobi field
(`MixedODE.mixed_ode` for the linearized phase equation, then `linearized_geodesic_jacobi` and
`jacobi_of_local_coordinates`). (4) `bridgeB_noConj`, with reader B's variation vector `Lin` of the
frozen one (`jacobi_eq_Lin`). General tools: `contMDiff_id_EF`, `mfderiv_curve`, `fieldCoord_curve`.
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

/-- The derivative of a curve, written in the chart at its point. -/
theorem mfderiv_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type}
    [TopologicalSpace N] [ChartedSpace E N] {f : ℝ → N} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f s) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f s 1 = deriv (chartAt E (f s) ∘ f) s := by
  rw [mfderiv, if_pos hf]
  simp [writtenInExtChartAt, extChartAt, mfld_simps, chartAt_self_eq, tangentSpaceCastModel]
  exact one_smul ℝ (deriv (chartAt E (f s) ∘ f) s)

/-- Reader B's variation vector is `Lin` of the frozen one. -/
theorem jacobi_eq_Lin {f : ℝ → M} {s : ℝ} (hE : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f s)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ) I3 f s) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s 1 : EE) = Lin (mfderiv 𝓘(ℝ, ℝ) I3 f s 1) := by
  rw [mfderiv_curve hE, mfderiv_curve (E := E3) hF]
  have : (chartAt EE (f s) ∘ f) = Lin ∘ (chartAt E3 (f s) ∘ f) := rfl
  rw [this]
  simp only [deriv, Lin.comp_fderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rfl

/-- Field coordinates of the frozen variation vector: the `s`-derivative in the chart. -/
theorem fieldCoord_curve {f : ℝ → M} (hF : MDifferentiableAt 𝓘(ℝ, ℝ) I3 f 0)
    {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) (hsc : f 0 ∈ c.source) :
    mfderiv I3 I3 c (f 0) (mfderiv 𝓘(ℝ, ℝ) I3 f 0 1) = deriv (c ∘ f) 0 := by
  have hcd : MDifferentiableAt I3 I3 c (f 0) :=
    (mdifferentiable_of_mem_atlas hc).mdifferentiableAt hsc
  have h := mfderiv_comp (I' := I3) 0 hcd hF
  have h2 : mfderiv 𝓘(ℝ, ℝ) I3 (c ∘ f) 0 1 = mfderiv I3 I3 c (f 0) (mfderiv 𝓘(ℝ, ℝ) I3 f 0 1) := by
    rw [h]; rfl
  rw [← h2, mfderiv_eq_fderiv]
  rfl

section Variation
variable {H : ℝ → ℝ → M} (hHF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I3 ∞ (fun p : ℝ × ℝ => H p.1 p.2))
include hHF

theorem F_contDiffAt {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {p : ℝ × ℝ}
    (hp : H p.1 p.2 ∈ c.source) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => c (H q.1 q.2)) p :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hp).comp p (hHF p))

theorem src_eventually {c : OpenPartialHomeomorph M E3} {p : ℝ × ℝ} (hp : H p.1 p.2 ∈ c.source) :
    ∀ᶠ q in 𝓝 p, H q.1 q.2 ∈ c.source :=
  hHF.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)

theorem deriv_slice {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {p : ℝ × ℝ}
    (hp : H p.1 p.2 ∈ c.source) :
    deriv (c ∘ H p.1) p.2 = fderiv ℝ (fun q : ℝ × ℝ => c (H q.1 q.2)) p (0, 1) := by
  have hd := (F_contDiffAt hHF hc hp).differentiableAt (by simp)
  have he : HasDerivAt (fun t' : ℝ => ((p.1, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2 (by simpa using he)).deriv

theorem deriv_slice_s {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : H 0 t ∈ c.source) :
    deriv (fun s => c (H s t)) 0 = fderiv ℝ (fun q : ℝ × ℝ => c (H q.1 q.2)) (0, t) (1, 0) := by
  have hd := (F_contDiffAt hHF hc (p := (0, t)) ht).differentiableAt (by simp)
  have he : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using he)).deriv

theorem Z_eventually {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : H 0 t ∈ c.source) :
    (fun p : ℝ × ℝ => RiemannianCoordinates.chartPhase c (H p.1) p.2) =ᶠ[𝓝 ((0 : ℝ), t)]
      fun p => (c (H p.1 p.2), fderiv ℝ (fun q : ℝ × ℝ => c (H q.1 q.2)) p (0, 1)) := by
  filter_upwards [src_eventually hHF (p := (0, t)) ht] with p hp
  exact Prod.ext rfl (deriv_slice hHF hc hp)

theorem Z_contDiffAt {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : H 0 t ∈ c.source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => RiemannianCoordinates.chartPhase c (H p.1) p.2) (0, t) := by
  have hF := F_contDiffAt hHF hc (p := (0, t)) ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ (Z_eventually hHF hc ht)
  exact hF.prodMk ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem fst_fderiv_Z {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : H 0 t ∈ c.source) :
    (fderiv ℝ (fun p : ℝ × ℝ => RiemannianCoordinates.chartPhase c (H p.1) p.2) (0, t) (1, 0)).1 =
      fderiv ℝ (fun q : ℝ × ℝ => c (H q.1 q.2)) (0, t) (1, 0) := by
  have hF := F_contDiffAt hHF hc (p := (0, t)) ht
  rw [(Z_eventually hHF hc ht).fderiv_eq]
  rw [DifferentiableAt.fderiv_prodMk (hF.differentiableAt (by simp))
    (((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))]
  rfl

end Variation

section Jacobi
variable {H : ℝ → ℝ → M} (hHF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I3 ∞ (fun p : ℝ × ℝ => H p.1 p.2))
variable (hgeo : ∀ s, IsGeodesicOn g (H s) univ)
include hHF hgeo

theorem curve_mdiff (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((s, t) : ℝ × ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact ((hHF.comp h1) 0).mdifferentiableAt (by simp)

/-- **The variation field of a family of frozen geodesics is a frozen Jacobi field.** -/
theorem frozen_jacobi :
    IsJacobiFieldOn g (H 0) (fun t => mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) univ := by
  apply RiemannianCoordinates.jacobi_of_local_coordinates g isOpen_univ (hgeo 0).1
  intro s₀ _
  set c := chartAt E3 (H 0 s₀) with hcdef
  have hc : c ∈ atlas E3 M := chart_mem_atlas E3 (H 0 s₀)
  have hs₀ : H 0 s₀ ∈ c.source := mem_chart_source E3 (H 0 s₀)
  set U : Set ℝ := {t | H 0 t ∈ c.source} with hUdef
  have hcont : Continuous (H 0) :=
    hHF.continuous.comp (continuous_const.prodMk continuous_id)
  have hU : IsOpen U := c.open_source.preimage hcont
  set F : ℝ × ℝ → E3 := fun q => c (H q.1 q.2) with hFdef
  set z := RiemannianCoordinates.chartPhase c (H 0) with hzdef
  set w : ℝ → E3 × E3 := fun t =>
    fderiv ℝ (fun p : ℝ × ℝ => RiemannianCoordinates.chartPhase c (H p.1) p.2) (0, t) (1, 0) with hwdef
  -- field coordinates are the `s`-derivative in the chart
  have hfc : ∀ t ∈ U, fieldCoordinates (H 0) (fun t => mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) c t =
      fderiv ℝ F (0, t) (1, 0) := by
    intro t ht
    rw [← deriv_slice_s hHF hc ht]
    exact fieldCoord_curve (curve_mdiff g hHF hgeo t) hc ht
  have hw1 : ∀ t ∈ U, (w t).1 = fderiv ℝ F (0, t) (1, 0) := fun t ht => fst_fderiv_Z hHF hc ht
  have hz1 : ∀ t ∈ U, (z t).1 ∈ c.target := fun t ht => c.map_source ht
  have hzd : ∀ t ∈ U, HasDerivAt z (RiemannianCoordinates.geodesicPhase g c (z t)) t :=
    fun t ht => RiemannianCoordinates.geodesic_chartPhase_ode g isOpen_univ (hgeo 0) (mem_univ t) hc ht
  have hwd : ∀ t ∈ U, HasDerivAt w
      (fderiv ℝ (RiemannianCoordinates.geodesicPhase g c) (z t) (w t)) t := by
    intro t ht
    apply MixedODE.mixed_ode (Z_contDiffAt hHF hc ht)
      ((RiemannianCoordinates.geodesicPhase_smoothAt g hc (hz1 t ht)).differentiableAt (by simp))
    filter_upwards [src_eventually hHF (p := (0, t)) ht] with p hp
    exact RiemannianCoordinates.geodesic_chartPhase_ode g isOpen_univ (hgeo p.1) (mem_univ p.2) hc hp
  have key := RiemannianCoordinates.linearized_geodesic_jacobi g hc hU hz1 hzd hwd (s := s₀) hs₀
  -- the field coordinates agree with `(w ·).1` near every point of `U`
  have hev : ∀ t ∈ U, (fun r => (w r).1) =ᶠ[𝓝 t]
      fieldCoordinates (H 0) (fun t => mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) c := by
    intro t ht
    filter_upwards [hU.mem_nhds ht] with r hr
    rw [hw1 r hr, hfc r hr]
  have hx : (fun t => (z t).1) = (c ∘ H 0) := rfl
  refine ⟨c, hc, hs₀, ?_, ?_⟩
  · have hsm : ContDiffAt ℝ ∞ (fun t => fderiv ℝ F (0, t) (1, 0)) s₀ :=
      (((F_contDiffAt hHF hc (p := (0, s₀)) hs₀).fderiv_right (m := ∞) (by simp)).comp s₀
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs₀] with r hr
    exact hfc r hr
  · rw [hx] at key
    have hin : (fun r => alongDerivative g c (c ∘ H 0) (fun r => (w r).1) r) =ᶠ[𝓝 s₀]
        (fun r => alongDerivative g c (c ∘ H 0)
          (fieldCoordinates (H 0) (fun t => mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) c) r) := by
      filter_upwards [hU.mem_nhds hs₀] with r hr
      exact RiemannianCoordinates.along_congr g c Filter.EventuallyEq.rfl (hev r hr)
    rw [RiemannianCoordinates.along_congr g c Filter.EventuallyEq.rfl hin] at key
    rw [show (w s₀).1 = fieldCoordinates (H 0) (fun t => mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) c s₀
      from (hev s₀ hs₀).self_of_nhds] at key
    exact key

end Jacobi

/-- **`BridgeB_noConj` proved.** -/
theorem bridgeB_noConj : BridgeB_noConj := by
  intro M _ _ _ g hg
  refine ⟨hOf g, ?_⟩
  rintro H ⟨hHsm, hgeoR⟩ a b hab ha hb t
  have hHF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I3 ∞ (fun p : ℝ × ℝ => H p.1 p.2) :=
    contMDiff_id_EF.comp hHsm
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, ℝ) I3 ∞ (H s) := fun s =>
    hHF.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hgeo : ∀ s, IsGeodesicOn g (H s) univ := fun s => frozen_isGeodesicOn g (hgeoR s) (hslice s)
  have hJ := frozen_jacobi g hHF hgeo
  have hE : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s t) 0 := fun t =>
    ((hHsm.comp (contDiff_id.prodMk contDiff_const).contMDiff) 0).mdifferentiableAt (by simp)
  have hrel : ∀ t, ReaderB.Conj.jacobi H t = Lin (mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1) :=
    fun t => jacobi_eq_Lin (hE t) (curve_mdiff g hHF hgeo t)
  have h0 : ∀ t, ReaderB.Conj.jacobi H t = 0 → mfderiv 𝓘(ℝ, ℝ) I3 (fun s => H s t) 0 1 = 0 := by
    intro t ht
    rw [hrel t] at ht
    exact (Lin.map_eq_zero_iff).mp ht
  have := hg univ isOpen_univ ordConnected_univ (H 0) (hgeo 0) _ hJ a (mem_univ a) b (mem_univ b)
    hab (h0 a ha) (h0 b hb) t (mem_univ t)
  rw [hrel t, this]
  exact map_zero Lin

end Forward

end CPBridge

#print axioms CPBridge.bridgeB_noConj
