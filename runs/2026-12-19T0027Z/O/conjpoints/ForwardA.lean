import Closure.CPForward

/-!
# O143 forward bridge, reader A: `BridgeA_noConj` (run 2026-12-19T0027Z)

A frozen metric without conjugate points gives a reader-A coordinate metric without conjugate points.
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

theorem Lin_symm_apply (u : EE) (i : Fin 3) : Lin.symm u i = u i := rfl

theorem ebasis_eq (i : Fin 3) : ReaderA.ConjPoints.ebasis i = Lin (basisVector i) := (Lin_basis i).symm

/-- A reader-A partial derivative of a function of `Lin.symm y` is the frozen one. -/
theorem pd_eq (f : E3 → ℝ) (y : EE) (i : Fin 3) :
    ReaderA.ConjPoints.pd (f ∘ Lin.symm) y i = coordPartial f (Lin.symm y) i := by
  unfold ReaderA.ConjPoints.pd coordPartial
  rw [Lin.symm.comp_right_fderiv, ebasis_eq]
  simp

/-- The derivative of a map conjugated by `Lin`. -/
theorem fderiv_conj (h : E3 → E3) (y ξ : EE) :
    fderiv ℝ (Lin ∘ h ∘ Lin.symm) y ξ = Lin (fderiv ℝ h (Lin.symm y) (Lin.symm ξ)) := by
  rw [Lin.comp_fderiv, Lin.symm.comp_right_fderiv]
  rfl

theorem fderiv_Lin_symm (F : E3 → ℝ) (a v : E3) :
    fderiv ℝ (fun z => F (Lin.symm z)) (Lin a) (Lin v) = fderiv ℝ F a v := by
  show fderiv ℝ (F ∘ Lin.symm) (Lin a) (Lin v) = _
  rw [Lin.symm.comp_right_fderiv]; simp

theorem mem_trans_Lh_target {M : Type} [TopologicalSpace M] (c : OpenPartialHomeomorph M E3)
    (y : EE) : y ∈ (c ≫ₕ Lh).target ↔ Lin.symm y ∈ c.target := by
  rw [OpenPartialHomeomorph.trans_target]; simp [Lh]

theorem trans_Lh_source {M : Type} [TopologicalSpace M] (c : OpenPartialHomeomorph M E3) :
    (c ≫ₕ Lh).source = c.source := by
  rw [OpenPartialHomeomorph.trans_source]; simp [Lh]

theorem trans_Lh_symm_coe {M : Type} [TopologicalSpace M] (c : OpenPartialHomeomorph M E3) :
    (((c ≫ₕ Lh) ≫ₕ Lh.symm).symm : E3 → M) = c.symm := by
  funext x; simp [Lh]

section ForwardA
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable (g : SmoothMetric M)

/-- Reader A's coordinate metric of a frozen metric: the frozen matrix in the frozen chart under `e`. -/
noncomputable def GOf : ReaderA.ConjPoints.MetricCoords M :=
  fun e y => metricMatrix g (e ≫ₕ Lh.symm) (Lin.symm y)

theorem GOf_atlas (c : OpenPartialHomeomorph M E3) (y : EE) :
    GOf g (c ≫ₕ Lh) y = metricMatrix g c (Lin.symm y) := by
  unfold GOf metricMatrix
  rw [trans_Lh_symm_coe]

theorem metricMatrix_symm (c : OpenPartialHomeomorph M E3) (x : E3) (i j : Fin 3) :
    metricMatrix g c x i j = metricMatrix g c x j i :=
  RiemannianCoordinates.chartBilin_symm g c x (basisVector i) (basisVector j)

theorem metricMatrix_posDef {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {x : E3}
    (hx : x ∈ c.target) : (metricMatrix g c x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact metricMatrix_symm g c x j i
  · intro v hv
    have h := RiemannianCoordinates.chartBilin_pos g hc hx hv
    rw [chartBilin_expand] at h
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    convert h using 2 with i _
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem bil_eq_chartBilin (c : OpenPartialHomeomorph M E3) (x : E3) (ξ ζ : EE) :
    ReaderA.ConjPoints.bil (metricMatrix g c x) ξ ζ =
      RiemannianCoordinates.chartBilin g c x (Lin.symm ξ) (Lin.symm ζ) := by
  rw [chartBilin_expand]; rfl

theorem isSmoothMetric_GOf : ReaderA.ConjPoints.IsSmoothMetric (GOf g) where
  smooth := by
    rintro _ ⟨c, hc, rfl⟩ i j y hy
    have hx : Lin.symm y ∈ c.target := (mem_trans_Lh_target c y).1 hy
    have hM := RiemannianCoordinates.matrix_smoothAt g hc hx
    have hij : ContDiffAt ℝ ∞ (fun x => metricMatrix g c x i j) (Lin.symm y) :=
      contDiffAt_pi.1 (contDiffAt_pi.1 hM i) j
    have h2 : ContDiffAt ℝ ∞ (fun y' => metricMatrix g c (Lin.symm y') i j) y :=
      hij.comp y Lin.symm.contDiff.contDiffAt
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)).contDiffWithinAt
    show GOf g _ y' i j = _
    rw [GOf_atlas]
  posDef := by
    rintro _ ⟨c, hc, rfl⟩ y hy
    rw [GOf_atlas]
    exact metricMatrix_posDef g hc ((mem_trans_Lh_target c y).1 hy)
  compat := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy hy' ξ ζ
    have hx : Lin.symm y ∈ c.target := (mem_trans_Lh_target c y).1 hy
    have hsrc : c.symm (Lin.symm y) ∈ d.source := by
      rw [trans_Lh_source] at hy'; simpa [Lh] using hy'
    have htr : ReaderA.ConjPoints.trans (c ≫ₕ Lh) (d ≫ₕ Lh) = Lin ∘ (d ∘ c.symm) ∘ Lin.symm := rfl
    rw [GOf_atlas, GOf_atlas, bil_eq_chartBilin, bil_eq_chartBilin, htr, fderiv_conj, fderiv_conj,
      RiemannianCoordinates.chart_metric_transform g hc hd hx hsrc]
    simp

theorem pd_mm (c : OpenPartialHomeomorph M E3) (y : EE) (a b i : Fin 3) :
    ReaderA.ConjPoints.pd (fun z => metricMatrix g c (Lin.symm z) a b) y i =
      coordPartial (fun x => metricMatrix g c x a b) (Lin.symm y) i :=
  pd_eq (fun x => metricMatrix g c x a b) y i

theorem christoffel_GOf (c : OpenPartialHomeomorph M E3) (y : EE) (k i j : Fin 3) :
    ReaderA.ConjPoints.christoffel (GOf g) (c ≫ₕ Lh) y k i j =
      christoffel g c (Lin.symm y) k i j := by
  unfold ReaderA.ConjPoints.christoffel christoffel
  simp only [GOf_atlas, one_div, pd_mm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : ∀ a b, (fun x => metricMatrix g c x a b) = (fun x => metricMatrix g c x b a) := by
    intro a b; funext x; exact metricMatrix_symm g c x a b
  rw [hs j l, hs i l]


/-! ## Reader-A geodesics are frozen geodesics -/

theorem deriv_Lin_comp (f : ℝ → E3) : deriv (Lin ∘ f) = fun t => Lin (deriv f t) := by
  funext t
  simp only [deriv, Lin.comp_fderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem deriv2_Lin_comp (f : ℝ → E3) (t : ℝ) :
    deriv (deriv (Lin ∘ f)) t = Lin (deriv (deriv f) t) := by
  rw [deriv_Lin_comp]
  have : (fun t => Lin (deriv f t)) = Lin ∘ deriv f := rfl
  rw [this]
  simp only [deriv, Lin.comp_fderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem Lin_comp_symm (u : ℝ → EE) : Lin ∘ (Lin.symm ∘ u) = u := by
  funext t; simp

theorem contDiffOn_Lin_symm {u : ℝ → EE} {U : Set ℝ} (h : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (Lin.symm ∘ u) U :=
  Lin.symm.contDiff.comp_contDiffOn h

theorem contDiffOn_of_Lin {f : ℝ → E3} {U : Set ℝ} (h : ContDiffOn ℝ 2 (Lin ∘ f) U) :
    ContDiffOn ℝ 2 f U := by
  have := contDiffOn_Lin_symm h
  simpa [Function.comp_def] using this

/-- `HasDerivAt` of `f` and of `deriv f` from `C²` on an open set. -/
theorem hasDerivAt_of_C2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  have h1 : DifferentiableAt ℝ f t :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht)
  have hd : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have h2 : DifferentiableAt ℝ (deriv f) t :=
    (hd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht)
  exact ⟨h1.hasDerivAt, h2.hasDerivAt⟩

theorem coordCurve_eq {γ : ℝ → M} (c : OpenPartialHomeomorph M E3) :
    ReaderA.ConjPoints.coordCurve (c ≫ₕ Lh) γ = Lin ∘ (c ∘ γ) := rfl

section Geodesic
variable {g} {γ : ℝ → M} (hγ : ReaderA.ConjPoints.IsGeodesic (GOf g) γ)
include hγ

theorem geoA_smooth {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    ContDiffOn ℝ 2 (c ∘ γ) {t | γ t ∈ c.source} := by
  have h := hγ.smooth (c ≫ₕ Lh) ⟨c, hc, rfl⟩
  rw [coordCurve_eq, trans_Lh_source] at h
  exact contDiffOn_of_Lin h

theorem geoA_open (c : OpenPartialHomeomorph M E3) : IsOpen {t | γ t ∈ c.source} :=
  c.open_source.preimage hγ.cont

/-- Reader A's geodesic equation in a frozen chart is the frozen one. -/
theorem geoA_eq {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : γ t ∈ c.source) : alongDerivative g c (c ∘ γ) (deriv (c ∘ γ)) t = 0 := by
  funext k
  have hk := hγ.eqn (c ≫ₕ Lh) ⟨c, hc, rfl⟩ t (by rw [trans_Lh_source]; exact ht) k
  rw [coordCurve_eq, deriv2_Lin_comp, deriv_Lin_comp] at hk
  simp only [christoffel_GOf, Lin_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hk
  simp only [alongDerivative, connectionTerm, Pi.add_apply, Pi.zero_apply]
  rw [← hk]
  rfl

theorem geoA_phase {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : γ t ∈ c.source) :
    HasDerivAt (fun r => ((c ∘ γ) r, deriv (c ∘ γ) r))
      (RiemannianCoordinates.geodesicPhase g c ((c ∘ γ) t, deriv (c ∘ γ) t)) t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_of_C2 (geoA_open hγ c) (geoA_smooth hγ hc) ht
  rw [RiemannianCoordinates.geodesicPhase.eq_1]
  refine h1.prodMk ?_
  have he := geoA_eq hγ hc ht
  simp only [alongDerivative] at he
  rw [eq_neg_of_add_eq_zero_left he] at h2
  exact h2

/-- A reader-A geodesic is a frozen geodesic on the times it spends in a frozen chart. -/
theorem geoA_local {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    IsGeodesicOn g γ {t | γ t ∈ c.source} := by
  have h := RiemannianCoordinates.chart_geodesic g hc (geoA_open hγ c)
    (z := fun r => ((c ∘ γ) r, deriv (c ∘ γ) r)) (fun t ht => c.map_source ht)
    (fun t ht => geoA_phase hγ hc ht)
  exact RiemannianCoordinates.geodesic_congrOn g (geoA_open hγ c)
    (fun t ht => c.left_inv ht) h

/-- **A reader-A geodesic of `GOf g` is a frozen geodesic on `ℝ`.** -/
theorem geoA_frozen : IsGeodesicOn g γ univ := by
  refine ⟨fun t _ => ?_, fun d hd s _ hs => geoA_eq hγ hd hs⟩
  have hl := (geoA_local hγ (chart_mem_atlas E3 (γ t))).1
  exact (hl.contMDiffAt ((geoA_open hγ _).mem_nhds (mem_chart_source E3 (γ t)))).contMDiffWithinAt

end Geodesic

/-! ## Reader-A Jacobi fields are frozen Jacobi fields -/

/-- The frozen field of a reader-A field: its vector in the chart at the point, read back by `Lin.symm`. -/
noncomputable def JOf (γ : ℝ → M) (J : ReaderA.ConjPoints.FieldAlong M) :
    (t : ℝ) → TangentSpace I3 (γ t) :=
  fun t => (Lin.symm (ReaderA.ConjPoints.Jat J γ t) : E3)

theorem fc_chartAt (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I3 (γ t)) (t : ℝ) :
    fieldCoordinates γ V (chartAt E3 (γ t)) t = V t := by
  unfold fieldCoordinates
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E3 (γ t))]
  exact tangentCoordChange_self (mem_extChartAt_source (I := I3) (γ t))

section Jacobi
variable {g} {γ : ℝ → M} {J : ReaderA.ConjPoints.FieldAlong M}
  (hJ : ReaderA.ConjPoints.IsJacobiField (GOf g) γ J)
include hJ

/-- The frozen field coordinates of `JOf γ J` in a frozen chart are reader A's in the transported chart. -/
theorem fcA {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ} (ht : γ t ∈ c.source) :
    fieldCoordinates γ (JOf γ J) c t = Lin.symm (J (c ≫ₕ Lh) t) := by
  set c0 := chartAt E3 (γ t)
  have h1 := RiemannianCoordinates.field_coordinates_change (J := JOf γ J)
    (chart_mem_atlas E3 (γ t)) hc (mem_chart_source E3 (γ t)) ht
  rw [fc_chartAt] at h1
  rw [← h1]
  have hco := hJ.compat (chartAt EE (γ t)) (chart_mem_atlas EE (γ t)) (c ≫ₕ Lh) ⟨c, hc, rfl⟩ t
    (mem_chart_source EE (γ t)) (by rw [trans_Lh_source]; exact ht)
  have htr : ReaderA.ConjPoints.trans (chartAt EE (γ t)) (c ≫ₕ Lh) =
      Lin ∘ (c ∘ c0.symm) ∘ Lin.symm := rfl
  have hpt : (chartAt EE (γ t)) (γ t) = Lin (c0 (γ t)) := rfl
  rw [htr, hpt, fderiv_conj] at hco
  rw [hco, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem jacA_smooth {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    ContDiffOn ℝ 2 (Lin.symm ∘ J (c ≫ₕ Lh)) {t | γ t ∈ c.source} := by
  have h := hJ.smooth (c ≫ₕ Lh) ⟨c, hc, rfl⟩
  rw [trans_Lh_source] at h
  exact contDiffOn_Lin_symm h

theorem christoffel_GOf_fun (c : OpenPartialHomeomorph M E3) (k i j : Fin 3) :
    (fun z => ReaderA.ConjPoints.christoffel (GOf g) (c ≫ₕ Lh) z k i j) =
      (fun x => christoffel g c x k i j) ∘ Lin.symm := by
  funext z; exact christoffel_GOf g c z k i j

omit hJ in
theorem fderiv_chr (c : OpenPartialHomeomorph M E3) (k i j : Fin 3) (a v : E3) :
    fderiv ℝ (fun z => christoffel g c (Lin.symm z) k i j) (Lin a) (Lin v) =
      fderiv ℝ (fun y => christoffel g c y k i j) a v :=
  fderiv_Lin_symm (fun y => christoffel g c y k i j) a v

variable (hγ : ReaderA.ConjPoints.IsGeodesic (GOf g) γ)
include hγ

/-- Reader A's Jacobi equation in a frozen chart: the second component of the linearized phase equation. -/
theorem jacA_eq {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : γ t ∈ c.source) :
    deriv (deriv (Lin.symm ∘ J (c ≫ₕ Lh))) t =
      -((((fderiv ℝ (RiemannianCoordinates.connectionBilin g c) ((c ∘ γ) t))
            ((Lin.symm ∘ J (c ≫ₕ Lh)) t)) (deriv (c ∘ γ) t)) (deriv (c ∘ γ) t) +
        ((RiemannianCoordinates.connectionBilin g c ((c ∘ γ) t))
            (deriv (Lin.symm ∘ J (c ≫ₕ Lh)) t)) (deriv (c ∘ γ) t) +
        ((RiemannianCoordinates.connectionBilin g c ((c ∘ γ) t)) (deriv (c ∘ γ) t))
            (deriv (Lin.symm ∘ J (c ≫ₕ Lh)) t)) := by
  set ξ := Lin.symm ∘ J (c ≫ₕ Lh) with hξ
  have hJe : J (c ≫ₕ Lh) = Lin ∘ ξ := by rw [hξ, Lin_comp_symm]
  have hx : (c ∘ γ) t ∈ c.target := c.map_source ht
  funext k
  have hk := hJ.eqn (c ≫ₕ Lh) ⟨c, hc, rfl⟩ t (by rw [trans_Lh_source]; exact ht) k
  rw [coordCurve_eq, hJe, deriv2_Lin_comp, deriv_Lin_comp, deriv_Lin_comp] at hk
  simp only [christoffel_GOf_fun, Function.comp_apply, christoffel_GOf, Lin_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hk
  simp only [fderiv_chr] at hk
  rw [RiemannianCoordinates.connectionBilin_symm g c _ (deriv ξ t) (deriv (c ∘ γ) t)]
  have h1 := RiemannianCoordinates.connectionBilin_deriv_apply g hc hx (ξ t) (deriv (c ∘ γ) t)
    (deriv (c ∘ γ) t) k
  have h2 := RiemannianCoordinates.connectionBilin_apply g c ((c ∘ γ) t) (deriv (c ∘ γ) t)
    (deriv ξ t)
  simp only [Pi.neg_apply, Pi.add_apply, h1, h2, connectionTerm]
  simp only [Function.comp_apply] at hk ⊢
  linarith

/-- **A reader-A Jacobi field of `GOf g` along a reader-A geodesic gives a frozen Jacobi field.** -/
theorem jacA_frozen : IsJacobiFieldOn g γ (JOf γ J) univ := by
  apply RiemannianCoordinates.jacobi_of_local_coordinates g isOpen_univ (geoA_frozen hγ).1
  intro s _
  set c := chartAt E3 (γ s) with hcdef
  have hc : c ∈ atlas E3 M := chart_mem_atlas E3 (γ s)
  have hs : γ s ∈ c.source := mem_chart_source E3 (γ s)
  set U : Set ℝ := {t | γ t ∈ c.source} with hUdef
  have hU : IsOpen U := geoA_open hγ c
  set ξ := Lin.symm ∘ J (c ≫ₕ Lh) with hξdef
  set z : ℝ → E3 × E3 := fun r => ((c ∘ γ) r, deriv (c ∘ γ) r) with hzdef
  set w : ℝ → E3 × E3 := fun r => (ξ r, deriv ξ r) with hwdef
  have hz1 : ∀ t ∈ U, (z t).1 ∈ c.target := fun t ht => c.map_source ht
  have hzd : ∀ t ∈ U, HasDerivAt z (RiemannianCoordinates.geodesicPhase g c (z t)) t :=
    fun t ht => geoA_phase hγ hc ht
  have hwd : ∀ t ∈ U,
      HasDerivAt w (fderiv ℝ (RiemannianCoordinates.geodesicPhase g c) (z t) (w t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hasDerivAt_of_C2 hU (jacA_smooth hJ hc) ht
    rw [RiemannianCoordinates.geodesicPhase_fderiv_apply g hc (hz1 t ht)]
    refine h1.prodMk ?_
    rw [jacA_eq hJ hγ hc ht] at h2
    exact h2
  have key := RiemannianCoordinates.linearized_geodesic_jacobi g hc hU hz1 hzd hwd hs
  have hsm := RiemannianCoordinates.geodesicPhase_variation_smooth g hc hU hz1 hzd hwd
  have hev : ∀ t ∈ U, (fun r => (w r).1) =ᶠ[𝓝 t] fieldCoordinates γ (JOf γ J) c := by
    intro t ht
    filter_upwards [hU.mem_nhds ht] with r hr
    exact (fcA hJ hc hr).symm
  refine ⟨c, hc, hs, ?_, ?_⟩
  · have hξ : ContDiffOn ℝ ∞ (fun r => (w r).1) U :=
      contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hsm)
    exact (hξ.contDiffAt (hU.mem_nhds hs)).congr_of_eventuallyEq (hev s hs).symm
  · have hx : (fun t => (z t).1) = c ∘ γ := rfl
    rw [hx] at key
    have hin : (fun r => alongDerivative g c (c ∘ γ) (fun r => (w r).1) r) =ᶠ[𝓝 s]
        (fun r => alongDerivative g c (c ∘ γ) (fieldCoordinates γ (JOf γ J) c) r) := by
      filter_upwards [hU.mem_nhds hs] with r hr
      exact RiemannianCoordinates.along_congr g c Filter.EventuallyEq.rfl (hev r hr)
    rw [RiemannianCoordinates.along_congr g c Filter.EventuallyEq.rfl hin] at key
    rw [show (w s).1 = fieldCoordinates γ (JOf γ J) c s from (hev s hs).self_of_nhds] at key
    exact key

end Jacobi

end ForwardA

/-- **`BridgeA_noConj` proved** (statement of `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`,
restated verbatim in `Closure.ConjPointsLib`). -/
theorem bridgeA_noConj : BridgeA_noConj := by
  intro M _ _ _ g hg
  refine ⟨GOf g, isSmoothMetric_GOf g, ?_⟩
  intro γ hγ J hJ t₁ t₂ h12 h1 h2 t
  have h := hg univ isOpen_univ ordConnected_univ γ (geoA_frozen hγ) (JOf γ J) (jacA_frozen hJ hγ)
    t₁ (mem_univ _) t₂ (mem_univ _) h12 (show (Lin.symm (ReaderA.ConjPoints.Jat J γ t₁) : E3) = 0 by rw [h1, map_zero])
    (show (Lin.symm (ReaderA.ConjPoints.Jat J γ t₂) : E3) = 0 by rw [h2, map_zero]) t (mem_univ t)
  exact (Lin.symm.map_eq_zero_iff).mp h

/-- Reader A's `thm_main` closed outright from OpenAI's library. -/
theorem closure_A_reading_thm_main_outright : type_of% @ReaderA.ConjPoints.reading_thm_main :=
  closure_A_reading_thm_main bridgeA_noConj

/-- Reader A's abstract closed outright. -/
theorem closure_A_reading_abstract_outright :
    type_of% @ReaderA.ConjPoints.reading_abstract_conjpoints :=
  closure_A_reading_abstract_conjpoints bridgeA_noConj


end CPBridge

#print axioms CPBridge.bridgeA_noConj
#print axioms CPBridge.closure_A_reading_thm_main_outright
#print axioms CPBridge.closure_A_reading_abstract_outright
