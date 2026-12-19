import Closure.CPForwardA

/-!
# O143 reader A: no conjugate points transfers to any reader-A metric agreeing with a frozen one

Run 2026-12-19T0027Z. `ForwardA.lean` proves `BridgeA_noConj` for the coordinate metric `GOf g` of a
frozen metric. Here the same argument is run for any reader-A coordinate metric `G` whose matrices
agree with the frozen `metricMatrix g c` on every frozen atlas chart (`Agrees g G`; the Christoffel
symbols then agree on the chart targets): `noConj_of_agrees`. Used for reader A's sentence
"nonpositive sectional curvature implies no conjugate points" (`ClosureA2.lean`).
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

section Agree
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable (g : SmoothMetric M) (G : ReaderA.ConjPoints.MetricCoords M)

/-- Reader A's matrices agree with the frozen ones on every frozen atlas chart. -/
def Agrees : Prop :=
  ∀ c ∈ atlas E3 M, ∀ x ∈ c.target, G (c ≫ₕ Lh) (Lin x) = metricMatrix g c x

theorem agrees_GOf : Agrees g (GOf g) := by
  intro c _ x _
  rw [GOf_atlas, ContinuousLinearEquiv.symm_apply_apply]

variable {g G}

theorem G_eventually (hA : Agrees g G) {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M)
    {y : EE} (hy : Lin.symm y ∈ c.target) (a b : Fin 3) :
    (fun z => G (c ≫ₕ Lh) z a b) =ᶠ[𝓝 y] (fun x => metricMatrix g c x a b) ∘ Lin.symm := by
  have hopen : IsOpen (Lin.symm ⁻¹' c.target) := c.open_target.preimage Lin.symm.continuous
  filter_upwards [hopen.mem_nhds hy] with z hz
  have := hA c hc _ hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  simp only [Function.comp_apply, this]

theorem christoffel_agree (hA : Agrees g G) {c : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) {y : EE} (hy : Lin.symm y ∈ c.target) (k i j : Fin 3) :
    ReaderA.ConjPoints.christoffel G (c ≫ₕ Lh) y k i j = christoffel g c (Lin.symm y) k i j := by
  have hM : G (c ≫ₕ Lh) y = metricMatrix g c (Lin.symm y) := by
    ext a b; exact (G_eventually hA hc hy a b).self_of_nhds
  have hpd : ∀ a b l, ReaderA.ConjPoints.pd (fun z => G (c ≫ₕ Lh) z a b) y l =
      coordPartial (fun x => metricMatrix g c x a b) (Lin.symm y) l := by
    intro a b l
    unfold ReaderA.ConjPoints.pd
    rw [(G_eventually hA hc hy a b).fderiv_eq]
    exact pd_eq _ y l
  unfold ReaderA.ConjPoints.christoffel christoffel
  simp only [hM, hpd, one_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : ∀ a b, (fun x => metricMatrix g c x a b) = (fun x => metricMatrix g c x b a) := by
    intro a b; funext x; exact metricMatrix_symm g c x a b
  rw [hs j l, hs i l]

theorem fderiv_chr_agree (hA : Agrees g G) {c : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) {y : EE} (hy : Lin.symm y ∈ c.target) (k i j : Fin 3) (v : EE) :
    fderiv ℝ (fun z => ReaderA.ConjPoints.christoffel G (c ≫ₕ Lh) z k i j) y v =
      fderiv ℝ (fun x => christoffel g c x k i j) (Lin.symm y) (Lin.symm v) := by
  have hopen : IsOpen (Lin.symm ⁻¹' c.target) := c.open_target.preimage Lin.symm.continuous
  have hev : (fun z => ReaderA.ConjPoints.christoffel G (c ≫ₕ Lh) z k i j) =ᶠ[𝓝 y]
      (fun x => christoffel g c x k i j) ∘ Lin.symm := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact christoffel_agree hA hc hz k i j
  rw [hev.fderiv_eq, Lin.symm.comp_right_fderiv]
  rfl

section Geodesic
variable {γ : ℝ → M} (hA : Agrees g G) (hγ : ReaderA.ConjPoints.IsGeodesic G γ)
include hγ

theorem geo2_smooth {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    ContDiffOn ℝ 2 (c ∘ γ) {t | γ t ∈ c.source} := by
  have h := hγ.smooth (c ≫ₕ Lh) ⟨c, hc, rfl⟩
  rw [coordCurve_eq, trans_Lh_source] at h
  exact contDiffOn_of_Lin h

theorem geo2_open (c : OpenPartialHomeomorph M E3) : IsOpen {t | γ t ∈ c.source} :=
  c.open_source.preimage hγ.cont

include hA

theorem geo2_eq {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : γ t ∈ c.source) : alongDerivative g c (c ∘ γ) (deriv (c ∘ γ)) t = 0 := by
  funext k
  have hy : Lin.symm (Lin (c (γ t))) ∈ c.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact c.map_source ht
  have hk := hγ.eqn (c ≫ₕ Lh) ⟨c, hc, rfl⟩ t (by rw [trans_Lh_source]; exact ht) k
  rw [coordCurve_eq, deriv2_Lin_comp, deriv_Lin_comp] at hk
  simp only [Function.comp_apply] at hk
  simp only [christoffel_agree hA hc hy, Lin_apply, ContinuousLinearEquiv.symm_apply_apply] at hk
  simp only [alongDerivative, connectionTerm, Pi.add_apply, Pi.zero_apply]
  rw [← hk]
  rfl

theorem geo2_phase {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
    (ht : γ t ∈ c.source) :
    HasDerivAt (fun r => ((c ∘ γ) r, deriv (c ∘ γ) r))
      (RiemannianCoordinates.geodesicPhase g c ((c ∘ γ) t, deriv (c ∘ γ) t)) t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_of_C2 (geo2_open hγ c) (geo2_smooth hγ hc) ht
  rw [RiemannianCoordinates.geodesicPhase.eq_1]
  refine h1.prodMk ?_
  have he := geo2_eq hA hγ hc ht
  simp only [alongDerivative] at he
  rw [eq_neg_of_add_eq_zero_left he] at h2
  exact h2

theorem geo2_local {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    IsGeodesicOn g γ {t | γ t ∈ c.source} := by
  have h := RiemannianCoordinates.chart_geodesic g hc (geo2_open hγ c)
    (z := fun r => ((c ∘ γ) r, deriv (c ∘ γ) r)) (fun t ht => c.map_source ht)
    (fun t ht => geo2_phase hA hγ hc ht)
  exact RiemannianCoordinates.geodesic_congrOn g (geo2_open hγ c)
    (fun t ht => c.left_inv ht) h

theorem geo2_frozen : IsGeodesicOn g γ univ := by
  refine ⟨fun t _ => ?_, fun d hd s _ hs => geo2_eq hA hγ hd hs⟩
  have hl := (geo2_local hA hγ (chart_mem_atlas E3 (γ t))).1
  exact (hl.contMDiffAt ((geo2_open hγ _).mem_nhds (mem_chart_source E3 (γ t)))).contMDiffWithinAt

end Geodesic

section Jacobi
variable {γ : ℝ → M} {J : ReaderA.ConjPoints.FieldAlong M}
  (hJ : ReaderA.ConjPoints.IsJacobiField G γ J)
include hJ

theorem fc2 {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ} (ht : γ t ∈ c.source) :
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

theorem jac2_smooth {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) :
    ContDiffOn ℝ 2 (Lin.symm ∘ J (c ≫ₕ Lh)) {t | γ t ∈ c.source} := by
  have h := hJ.smooth (c ≫ₕ Lh) ⟨c, hc, rfl⟩
  rw [trans_Lh_source] at h
  exact contDiffOn_Lin_symm h

variable (hA : Agrees g G)
include hA

theorem jac2_eq {c : OpenPartialHomeomorph M E3} (hc : c ∈ atlas E3 M) {t : ℝ}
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
  have hy : Lin.symm (Lin (c (γ t))) ∈ c.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact c.map_source ht
  funext k
  have hk := hJ.eqn (c ≫ₕ Lh) ⟨c, hc, rfl⟩ t (by rw [trans_Lh_source]; exact ht) k
  rw [coordCurve_eq, hJe, deriv2_Lin_comp, deriv_Lin_comp, deriv_Lin_comp] at hk
  simp only [Function.comp_apply] at hk
  simp only [fderiv_chr_agree hA hc hy, christoffel_agree hA hc hy, Lin_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hk
  rw [RiemannianCoordinates.connectionBilin_symm g c _ (deriv ξ t) (deriv (c ∘ γ) t)]
  have h1 := RiemannianCoordinates.connectionBilin_deriv_apply g hc hx (ξ t) (deriv (c ∘ γ) t)
    (deriv (c ∘ γ) t) k
  have h2 := RiemannianCoordinates.connectionBilin_apply g c ((c ∘ γ) t) (deriv (c ∘ γ) t)
    (deriv ξ t)
  simp only [Pi.neg_apply, Pi.add_apply, h1, h2, connectionTerm]
  simp only [Function.comp_apply] at hk ⊢
  linarith

variable (hγ : ReaderA.ConjPoints.IsGeodesic G γ)
include hγ

theorem jac2_frozen : IsJacobiFieldOn g γ (JOf γ J) univ := by
  apply RiemannianCoordinates.jacobi_of_local_coordinates g isOpen_univ (geo2_frozen hA hγ).1
  intro s _
  set c := chartAt E3 (γ s) with hcdef
  have hc : c ∈ atlas E3 M := chart_mem_atlas E3 (γ s)
  have hs : γ s ∈ c.source := mem_chart_source E3 (γ s)
  set U : Set ℝ := {t | γ t ∈ c.source} with hUdef
  have hU : IsOpen U := geo2_open hγ c
  set ξ := Lin.symm ∘ J (c ≫ₕ Lh) with hξdef
  set z : ℝ → E3 × E3 := fun r => ((c ∘ γ) r, deriv (c ∘ γ) r) with hzdef
  set w : ℝ → E3 × E3 := fun r => (ξ r, deriv ξ r) with hwdef
  have hz1 : ∀ t ∈ U, (z t).1 ∈ c.target := fun t ht => c.map_source ht
  have hzd : ∀ t ∈ U, HasDerivAt z (RiemannianCoordinates.geodesicPhase g c (z t)) t :=
    fun t ht => geo2_phase hA hγ hc ht
  have hwd : ∀ t ∈ U,
      HasDerivAt w (fderiv ℝ (RiemannianCoordinates.geodesicPhase g c) (z t) (w t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hasDerivAt_of_C2 hU (jac2_smooth hJ hc) ht
    rw [RiemannianCoordinates.geodesicPhase_fderiv_apply g hc (hz1 t ht)]
    refine h1.prodMk ?_
    rw [jac2_eq hJ hA hc ht] at h2
    exact h2
  have key := RiemannianCoordinates.linearized_geodesic_jacobi g hc hU hz1 hzd hwd hs
  have hsm := RiemannianCoordinates.geodesicPhase_variation_smooth g hc hU hz1 hzd hwd
  have hev : ∀ t ∈ U, (fun r => (w r).1) =ᶠ[𝓝 t] fieldCoordinates γ (JOf γ J) c := by
    intro t ht
    filter_upwards [hU.mem_nhds ht] with r hr
    exact (fc2 hJ hc hr).symm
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

/-- **No conjugate points transfers** from a frozen metric to any reader-A metric agreeing with it. -/
theorem noConj_of_agrees (hA : Agrees g G) (hg : NoConjugatePoints g) :
    ReaderA.ConjPoints.NoConjugatePoints G := by
  intro γ hγ J hJ t₁ t₂ h12 h1 h2 t
  have h := hg univ isOpen_univ ordConnected_univ γ (geo2_frozen hA hγ) (JOf γ J)
    (jac2_frozen hJ hA hγ) t₁ (mem_univ _) t₂ (mem_univ _) h12
    (show (Lin.symm (ReaderA.ConjPoints.Jat J γ t₁) : E3) = 0 by rw [h1, map_zero])
    (show (Lin.symm (ReaderA.ConjPoints.Jat J γ t₂) : E3) = 0 by rw [h2, map_zero]) t (mem_univ t)
  exact (Lin.symm.map_eq_zero_iff).mp h

end Agree

end CPBridge

#print axioms CPBridge.noConj_of_agrees
