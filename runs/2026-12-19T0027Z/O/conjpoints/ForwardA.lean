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

end ForwardA

end CPBridge
