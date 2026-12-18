import Closure.CPBridgeB

/-!
# O143 reader B, nonpositive curvature: the reader's chart data are the frozen chart data

Run 2026-12-18T2227Z. Continues `Closure.CPBridgeB`: with `gB := h.g` for a reader-B metric `h`,
the frozen metric `gMetric` has, in the frozen chart at `p`, the matrix, Christoffel symbols and
curvature coefficients of the reader's chart at `p` (at the `Lin`-image of the point), so reader
B's `NonposCurv` gives the frozen `NonpositiveSectionalCurvature` (`bridgeB_nonpos`).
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

theorem Lin_apply (u : E3) (i : Fin 3) : Lin u i = u i := rfl

theorem Lin_basis (i : Fin 3) : Lin (basisVector i) = EuclideanSpace.single i 1 := by
  ext k; simp [Lin_apply, basisVector, Pi.single_apply, EuclideanSpace.single_apply]

/-! ## Frozen-side facts -/

theorem bilin_expand (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (w u : E3) :
    B w u = ∑ i, ∑ j, w i * u j * B (basisVector i) (basisVector j) := by
  conv_lhs => rw [sum_basis w, sum_basis u]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem chartBilin_expand {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M) (c : OpenPartialHomeomorph M E3) (x w u : E3) :
    RiemannianCoordinates.chartBilin g c x w u =
      ∑ i, ∑ j, metricMatrix g c x i j * w i * u j := by
  have := bilin_expand (RiemannianCoordinates.chartBilin g c x) w u
  rw [this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : RiemannianCoordinates.chartBilin g c x (basisVector i) (basisVector j) =
      metricMatrix g c x i j := rfl
  rw [this]; ring

/-- Tensoriality packaged: nonpositive at every point in some chart gives the frozen predicate. -/
theorem nonpos_of_nonposAt {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M) (h : ∀ p, RiemannianCoordinates.NonpositiveAt g p) :
    NonpositiveSectionalCurvature g := by
  intro c hc x hx u v
  have hp : c.symm x ∈ c.source := c.map_target hx
  have h1 := h (c.symm x) c hc hp u v
  rw [c.right_inv hx, chartBilin_expand] at h1
  convert h1 using 2

/-- A partial derivative of a function that is, near `z`, a function of `Lin z`. -/
theorem coordPartial_of_eventually {f : E3 → ℝ} {F : EE → ℝ} {z : E3}
    (hf : f =ᶠ[𝓝 z] F ∘ Lin) (j : Fin 3) :
    coordPartial f z j = fderiv ℝ F (Lin z) (EuclideanSpace.single j 1) := by
  unfold coordPartial
  rw [hf.fderiv_eq, Lin.comp_right_fderiv, ← Lin_basis j]
  rfl

section Reader
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]

theorem chartEE_target {x₀ : M} {z : E3} (hz : z ∈ (chartAt E3 x₀).target) :
    Lin z ∈ (chartAt EE x₀).target := by
  show Lin z ∈ (chartAt E3 x₀ ≫ₕ Lh).target
  rw [OpenPartialHomeomorph.trans_target]
  simpa [Lh] using hz

theorem chartEE_symm (x₀ : M) (z : E3) : (chartAt EE x₀).symm (Lin z) = (chartAt E3 x₀).symm z := by
  show (chartAt E3 x₀ ≫ₕ Lh).symm (Lin z) = _
  simp [Lh]

variable (h : ReaderB.Conj.RMetric M)

theorem mfderiv_ext_eucl_symm (x₀ : M) {z : E3} (hz : z ∈ (chartAt E3 x₀).target) (v : E3) :
    (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) (extChartAt 𝓘(ℝ, EE) x₀).symm (Lin z) (Lin v) : EE) =
      Lin (Dc x₀ z v) := by
  have hf : ((extChartAt 𝓘(ℝ, EE) x₀).symm : EE → M) = (chartAt EE x₀).symm :=
    extChartAt_symm_self x₀
  rw [hf]
  exact mfderiv_eucl_symm x₀ hz v

/-- The reader's form as a non-dependent function. -/
noncomputable def hform (q : M) (a b : EE) : ℝ := h.g q a b

theorem hform_congr {q q' : M} {a a' b b' : EE} (hq : q = q') (ha : a = a') (hb : b = b') :
    hform h q a b = hform h q' a' b' := by subst hq ha hb; rfl

/-- The frozen chart form of `gB := h.g` has the reader's components. -/
theorem Qm_eq_comp (x₀ : M) {z : E3} (hz : z ∈ (chartAt E3 x₀).target) (i j : Fin 3) :
    Qm (fun p => h.g p) x₀ z i j = ReaderB.Conj.comp h.g x₀ (Lin z) i j := by
  have hq : ((extChartAt 𝓘(ℝ, EE) x₀).symm (Lin z) : M) = (chartAt E3 x₀).symm z := by
    rw [extChartAt_symm_self x₀]; exact chartEE_symm x₀ z
  show hform h _ _ _ = hform h _ _ _
  refine hform_congr h hq.symm ?_ ?_
  · rw [← Lin_basis i, mfderiv_ext_eucl_symm x₀ hz]; rfl
  · rw [← Lin_basis j, mfderiv_ext_eucl_symm x₀ hz]; rfl

theorem hsm_of_reader (x₀ : M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => Qm (fun p => h.g p) x₀ z i j) (chartAt E3 x₀).target := by
  have hs := h.smooth x₀ i j
  rw [extChartAt_target_self] at hs
  have h2 : ContDiffOn ℝ ∞ (fun z => ReaderB.Conj.comp h.g x₀ (Lin z) i j) (chartAt E3 x₀).target :=
    hs.comp Lin.contDiff.contDiffOn (fun z hz => chartEE_target hz)
  exact h2.congr fun z hz => Qm_eq_comp h x₀ hz i j

/-- The frozen metric of a reader-B metric. -/
noncomputable def gOf : SmoothMetric M :=
  gMetric (fun p => h.g p) (fun p v w => h.symm p v w) (fun p w hw => h.pos p w hw)
    (hsm_of_reader h)

variable {h}

theorem comp_symm (x₀ : M) (y : EE) (a b : Fin 3) :
    ReaderB.Conj.comp h.g x₀ y a b = ReaderB.Conj.comp h.g x₀ y b a :=
  h.symm _ _ _

theorem dg_symm (x₀ : M) (y : EE) (m a b : Fin 3) :
    ReaderB.Conj.dg h x₀ y m a b = ReaderB.Conj.dg h x₀ y m b a := by
  unfold ReaderB.Conj.dg
  congr 2
  funext w
  exact comp_symm x₀ w a b

theorem Gam_symm (x₀ : M) (y : EE) (k a b : Fin 3) :
    ReaderB.Conj.Gam h x₀ y k a b = ReaderB.Conj.Gam h x₀ y k b a := by
  unfold ReaderB.Conj.Gam
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dg_symm x₀ y l a b]
  ring

theorem dGam_symm (x₀ : M) (y : EE) (j l a b : Fin 3) :
    ReaderB.Conj.dGam h x₀ y j l a b = ReaderB.Conj.dGam h x₀ y j l b a := by
  unfold ReaderB.Conj.dGam
  congr 2
  funext w
  exact Gam_symm x₀ w l a b

variable (h)

theorem metricMatrix_eq (p : M) {z : E3} (hz : z ∈ (chartAt E3 p).target) (i j : Fin 3) :
    metricMatrix (gOf h) (chartAt E3 p) z i j = ReaderB.Conj.comp h.g p (Lin z) i j :=
  Qm_eq_comp h p hz i j

theorem metricMatrix_eventually (p : M) {z : E3} (hz : z ∈ (chartAt E3 p).target) (i j : Fin 3) :
    (fun y => metricMatrix (gOf h) (chartAt E3 p) y i j) =ᶠ[𝓝 z]
      (fun w => ReaderB.Conj.comp h.g p w i j) ∘ Lin := by
  filter_upwards [(chartAt E3 p).open_target.mem_nhds hz] with y hy
  exact metricMatrix_eq h p hy i j

theorem christoffel_eq (p : M) {z : E3} (hz : z ∈ (chartAt E3 p).target) (i j k : Fin 3) :
    christoffel (gOf h) (chartAt E3 p) z i j k = ReaderB.Conj.Gam h p (Lin z) i j k := by
  have hM : metricMatrix (gOf h) (chartAt E3 p) z = ReaderB.Conj.comp h.g p (Lin z) := by
    ext a b; exact metricMatrix_eq h p hz a b
  unfold christoffel ReaderB.Conj.Gam
  rw [hM]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coordPartial_of_eventually (metricMatrix_eventually h p hz l k),
    coordPartial_of_eventually (metricMatrix_eventually h p hz l j),
    coordPartial_of_eventually (metricMatrix_eventually h p hz j k)]
  have e1 : fderiv ℝ (fun w => ReaderB.Conj.comp h.g p w l k) (Lin z) (EuclideanSpace.single j 1) =
      ReaderB.Conj.dg h p (Lin z) j k l := by
    rw [dg_symm]; rfl
  have e2 : fderiv ℝ (fun w => ReaderB.Conj.comp h.g p w l j) (Lin z) (EuclideanSpace.single k 1) =
      ReaderB.Conj.dg h p (Lin z) k j l := by
    rw [dg_symm]; rfl
  have e3 : fderiv ℝ (fun w => ReaderB.Conj.comp h.g p w j k) (Lin z) (EuclideanSpace.single l 1) =
      ReaderB.Conj.dg h p (Lin z) l j k := rfl
  rw [e1, e2, e3]

theorem christoffel_eventually (p : M) {z : E3} (hz : z ∈ (chartAt E3 p).target) (i j k : Fin 3) :
    (fun y => christoffel (gOf h) (chartAt E3 p) y i j k) =ᶠ[𝓝 z]
      (fun w => ReaderB.Conj.Gam h p w i j k) ∘ Lin := by
  filter_upwards [(chartAt E3 p).open_target.mem_nhds hz] with y hy
  exact christoffel_eq h p hy i j k

theorem coeff_eq (p : M) {z : E3} (hz : z ∈ (chartAt E3 p).target) (l k i j : Fin 3) :
    curvatureCoefficient (gOf h) (chartAt E3 p) z l k i j = ReaderB.Conj.Riem h p (Lin z) l k i j := by
  unfold curvatureCoefficient ReaderB.Conj.Riem
  rw [coordPartial_of_eventually (christoffel_eventually h p hz l j k),
    coordPartial_of_eventually (christoffel_eventually h p hz l i k)]
  simp only [christoffel_eq h p hz]
  have e1 : fderiv ℝ (fun w => ReaderB.Conj.Gam h p w l j k) (Lin z) (EuclideanSpace.single i 1) =
      ReaderB.Conj.dGam h p (Lin z) i l k j := by
    rw [dGam_symm]; rfl
  have e2 : fderiv ℝ (fun w => ReaderB.Conj.Gam h p w l i k) (Lin z) (EuclideanSpace.single j 1) =
      ReaderB.Conj.dGam h p (Lin z) j l k i := by
    rw [dGam_symm]; rfl
  rw [e1, e2]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Gam_symm p (Lin z) a j k, Gam_symm p (Lin z) a i k]

/-- **Bridge B, backward, at a point:** the frozen curvature sign in the chart at `p`. -/
theorem nonposAt (hN : ReaderB.Conj.NonposCurv h) (p : M) :
    RiemannianCoordinates.NonpositiveAt (gOf h) p := by
  apply RiemannianCoordinates.nonpositiveAt_of_chart (gOf h) (chart_mem_atlas E3 p)
    (mem_chart_source E3 p)
  intro u v
  have hz : chartAt E3 p p ∈ (chartAt E3 p).target := mem_chart_target E3 p
  have hy : Lin (chartAt E3 p p) ∈ (extChartAt ReaderB.Conj.I3 p).target := by
    rw [extChartAt_target_self (E := EE)]; exact chartEE_target hz
  have hr := hN p _ hy (Lin u) (Lin v)
  rw [chartBilin_expand]
  simp only [curvatureTerm, coeff_eq h p hz, metricMatrix_eq h p hz]
  unfold ReaderB.Conj.rm at hr
  simp only [Lin_apply] at hr
  convert hr using 1
  simp only [Fin.sum_univ_three]
  ring

/-- **`BridgeB_nonpos` proved** (statement of `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`,
against OpenAI's library instead of the comparator challenge). -/
theorem bridgeB_nonpos :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
      (letI := euclCharts M
       haveI := euclCharts_isManifold (M := M)
       ∃ h : ReaderB.Conj.RMetric M, ReaderB.Conj.NonposCurv h) →
      ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g := by
  intro M _ _ _ ⟨h, hN⟩
  exact ⟨gOf h, nonpos_of_nonposAt _ (nonposAt h hN)⟩

end Reader

end CPBridge

#print axioms CPBridge.bridgeB_nonpos
