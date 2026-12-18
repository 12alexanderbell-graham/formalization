import Closure.CPBridgeB2

/-!
# O143 reader A, nonpositive curvature: a reader-A coordinate metric is a reader-B metric

Run 2026-12-18T2227Z. Proves `BridgeA_nonpos` of `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`
by reduction to `bridgeB_nonpos` (`Closure.CPBridgeB2`): reader A's family of coordinate matrices
`G e y` (one per chart of the transported atlas, tensor law `compat`) defines intrinsic forms
`hgA G q := bil (G (chartAt q) (chartAt q q))`; by the tensor law their components in the chart at
`x₀` are `G (chartAt x₀)`, so they form a reader-B `RMetric` whose curvature numerator `rm` is
reader A's `secNum` in the chart at `x₀`.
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

/-- The bilinear form of a matrix on `EE`. -/
noncomputable def bilCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : EE →L[ℝ] EE →L[ℝ] ℝ :=
  ∑ i, ∑ j, (EuclideanSpace.proj i : EE →L[ℝ] ℝ).smulRight
    (A i j • (EuclideanSpace.proj j : EE →L[ℝ] ℝ))

theorem bilCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : EE) :
    bilCLM A a b = ReaderA.ConjPoints.bil A a b := by
  simp only [bilCLM, ReaderA.ConjPoints.bil, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [EuclideanSpace.proj, ContinuousLinearMap.coe_comp', Function.comp_apply]
  ring_nf
  simp
  exact Or.inl (mul_comm _ _)

theorem bil_single (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ReaderA.ConjPoints.bil A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = A i j := by
  simp [ReaderA.ConjPoints.bil, EuclideanSpace.single_apply]

theorem bil_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (a b : EE) :
    ReaderA.ConjPoints.bil A a b = ReaderA.ConjPoints.bil A b a := by
  unfold ReaderA.ConjPoints.bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := hA.isHermitian.apply i j
  simp only [star_trivial] at this
  rw [this]; ring

theorem bil_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (a : EE) (ha : a ≠ 0) :
    0 < ReaderA.ConjPoints.bil A a a := by
  have hx : (fun i => a i) ≠ 0 := by
    intro h0; apply ha; ext i; exact congrFun h0 i
  have h1 := hA.dotProduct_mulVec_pos hx
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1
  unfold ReaderA.ConjPoints.bil
  convert h1 using 2 with i _
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

section ReaderAtoB
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable (G : ReaderA.ConjPoints.MetricCoords M)

/-- Intrinsic forms of reader A's coordinate metric, read in the chart at the point. -/
noncomputable def hgA (q : M) : EE →L[ℝ] EE →L[ℝ] ℝ := bilCLM (G (chartAt EE q) (chartAt EE q q))

variable {G}

theorem hgA_congr {q q' : M} {a a' b b' : EE} (hq : q = q') (ha : a = a') (hb : b = b') :
    hgA G q a b = hgA G q' a' b' := by subst hq ha hb; rfl

/-- The components of `hgA G` in the chart at `x₀` are reader A's matrix in that chart. -/
theorem comp_hgA (hG : ReaderA.ConjPoints.IsSmoothMetric G) (x₀ : M) {y : EE}
    (hy : y ∈ (chartAt EE x₀).target) (i j : Fin 3) :
    ReaderB.Conj.comp (fun q => hgA G q) x₀ y i j = G (chartAt EE x₀) y i j := by
  set q := (chartAt EE x₀).symm y with hq
  have hqs : q ∈ (chartAt EE q).source := mem_chart_source EE q
  have hD : ∀ v : EE, (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EE) (extChartAt 𝓘(ℝ, EE) x₀).symm y v : EE) =
      fderiv ℝ (ReaderA.ConjPoints.trans (chartAt EE x₀) (chartAt EE q)) y v := by
    intro v
    have hf : ((extChartAt 𝓘(ℝ, EE) x₀).symm : EE → M) = (chartAt EE x₀).symm :=
      extChartAt_symm_self x₀
    rw [hf, mfderiv_chart_symm x₀ hy]
    rfl
  have hc := hG.compat (chartAt EE x₀) (chart_mem_atlas EE x₀) (chartAt EE q)
    (chart_mem_atlas EE q) y hy hqs (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [bil_single] at hc
  have hext : ((extChartAt 𝓘(ℝ, EE) x₀).symm y : M) = q := by
    rw [extChartAt_symm_self x₀]
  have htr : ReaderA.ConjPoints.trans (chartAt EE x₀) (chartAt EE q) y = chartAt EE q q := rfl
  have key : ReaderB.Conj.comp (fun q => hgA G q) x₀ y i j =
      hgA G q (fderiv ℝ (ReaderA.ConjPoints.trans (chartAt EE x₀) (chartAt EE q)) y
          (EuclideanSpace.single i 1))
        (fderiv ℝ (ReaderA.ConjPoints.trans (chartAt EE x₀) (chartAt EE q)) y
          (EuclideanSpace.single j 1)) := by
    unfold ReaderB.Conj.comp
    exact hgA_congr hext (hD _) (hD _)
  rw [key, hc, htr]
  exact bilCLM_apply _ _ _

/-- Reader A's coordinate metric as a reader-B metric. -/
noncomputable def rOfA (hG : ReaderA.ConjPoints.IsSmoothMetric G) : ReaderB.Conj.RMetric M where
  g := fun q => hgA G q
  symm := fun q v w => by
    have hP := hG.posDef _ (chart_mem_atlas EE q) _ (mem_chart_target EE q)
    exact (bilCLM_apply _ v w).trans ((bil_symm hP v w).trans (bilCLM_apply _ w v).symm)
  pos := fun q v hv => by
    have hP := hG.posDef _ (chart_mem_atlas EE q) _ (mem_chart_target EE q)
    exact lt_of_lt_of_eq (bil_pos hP v hv) (bilCLM_apply _ v v).symm
  smooth := fun x₀ i j => by
    have hs := hG.smooth (chartAt EE x₀) (chart_mem_atlas EE x₀) i j
    rw [extChartAt_target_self (E := EE)]
    exact hs.congr fun y hy => comp_hgA hG x₀ hy i j

variable (hG : ReaderA.ConjPoints.IsSmoothMetric G)

theorem comp_eventually (x₀ : M) {y : EE} (hy : y ∈ (chartAt EE x₀).target) (i j : Fin 3) :
    (fun z => ReaderB.Conj.comp (rOfA hG).g x₀ z i j) =ᶠ[𝓝 y] (fun z => G (chartAt EE x₀) z i j) := by
  filter_upwards [(chartAt EE x₀).open_target.mem_nhds hy] with z hz
  exact comp_hgA hG x₀ hz i j

theorem dg_eq (x₀ : M) {y : EE} (hy : y ∈ (chartAt EE x₀).target) (k i j : Fin 3) :
    ReaderB.Conj.dg (rOfA hG) x₀ y k i j =
      ReaderA.ConjPoints.pd (fun z => G (chartAt EE x₀) z i j) y k := by
  unfold ReaderB.Conj.dg ReaderA.ConjPoints.pd ReaderA.ConjPoints.ebasis
  rw [(comp_eventually hG x₀ hy i j).fderiv_eq]

theorem Gam_eq (x₀ : M) {y : EE} (hy : y ∈ (chartAt EE x₀).target) (k i j : Fin 3) :
    ReaderB.Conj.Gam (rOfA hG) x₀ y k i j = ReaderA.ConjPoints.christoffel G (chartAt EE x₀) y k i j := by
  have hM : ReaderB.Conj.comp (rOfA hG).g x₀ y = G (chartAt EE x₀) y := by
    ext a b; exact comp_hgA hG x₀ hy a b
  unfold ReaderB.Conj.Gam ReaderA.ConjPoints.christoffel
  rw [hM, one_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dg_eq hG x₀ hy, dg_eq hG x₀ hy, dg_eq hG x₀ hy]

theorem Gam_eventually (x₀ : M) {y : EE} (hy : y ∈ (chartAt EE x₀).target) (k i j : Fin 3) :
    (fun z => ReaderA.ConjPoints.christoffel G (chartAt EE x₀) z k i j) =ᶠ[𝓝 y]
      (fun z => ReaderB.Conj.Gam (rOfA hG) x₀ z k i j) := by
  filter_upwards [(chartAt EE x₀).open_target.mem_nhds hy] with z hz
  exact (Gam_eq hG x₀ hz k i j).symm

theorem riemann_eq (x₀ : M) {y : EE} (hy : y ∈ (chartAt EE x₀).target) (l i j k : Fin 3) :
    ReaderA.ConjPoints.riemann G (chartAt EE x₀) y l j k i = ReaderB.Conj.Riem (rOfA hG) x₀ y l i j k := by
  unfold ReaderA.ConjPoints.riemann ReaderB.Conj.Riem ReaderA.ConjPoints.pd
  rw [(Gam_eventually hG x₀ hy l k i).fderiv_eq, (Gam_eventually hG x₀ hy l j i).fderiv_eq]
  have e1 : fderiv ℝ (fun z => ReaderB.Conj.Gam (rOfA hG) x₀ z l k i) y (ReaderA.ConjPoints.ebasis j) =
      ReaderB.Conj.dGam (rOfA hG) x₀ y j l i k := by
    rw [dGam_symm]; rfl
  have e2 : fderiv ℝ (fun z => ReaderB.Conj.Gam (rOfA hG) x₀ z l j i) y (ReaderA.ConjPoints.ebasis k) =
      ReaderB.Conj.dGam (rOfA hG) x₀ y k l i j := by
    rw [dGam_symm]; rfl
  rw [e1, e2]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Gam_eq hG x₀ hy l j m, ← Gam_eq hG x₀ hy m k i, ← Gam_eq hG x₀ hy l k m,
    ← Gam_eq hG x₀ hy m j i, Gam_symm x₀ y m k i, Gam_symm x₀ y m j i]

/-- Reader A's nonpositive curvature gives reader B's for `rOfA`. -/
theorem nonposB_of_A (hN : ReaderA.ConjPoints.NonposCurv G) : ReaderB.Conj.NonposCurv (rOfA hG) := by
  intro x₀ y hy X Y
  rw [extChartAt_target_self (E := EE)] at hy
  have hA := hN (chartAt EE x₀) (chart_mem_atlas EE x₀) y hy X Y
  unfold ReaderA.ConjPoints.secNum at hA
  have hR : ∀ m i j k, ReaderA.ConjPoints.riemann G (chartAt EE x₀) y m i j k =
      ReaderB.Conj.Riem (rOfA hG) x₀ y m k i j := fun m i j k => riemann_eq hG x₀ hy m k i j
  have h2 : ReaderA.ConjPoints.secNum G (chartAt EE x₀) y X Y = ∑ i, ∑ j, ∑ k, ∑ m, ∑ l,
      ReaderB.Conj.Riem (rOfA hG) x₀ y m k i j * X i * Y j * Y k *
        ReaderB.Conj.comp (rOfA hG).g x₀ y m l * X l := by
    unfold ReaderA.ConjPoints.secNum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [hR]
    congr 2
    exact (comp_hgA hG x₀ hy m l).symm
  have hA' : ReaderA.ConjPoints.secNum G (chartAt EE x₀) y X Y ≤ 0 := hA
  rw [h2] at hA'
  unfold ReaderB.Conj.rm
  convert hA' using 1
  simp only [Fin.sum_univ_three]
  ring

end ReaderAtoB

/-- **`BridgeA_nonpos` proved** (statement of `runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`,
against OpenAI's library). -/
theorem bridgeA_nonpos :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
      (letI := euclCharts M
       ∃ G : ReaderA.ConjPoints.MetricCoords M,
        ReaderA.ConjPoints.IsSmoothMetric G ∧ ReaderA.ConjPoints.NonposCurv G) →
      ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g := by
  intro M _ _ _ ⟨G, hG, hN⟩
  exact bridgeB_nonpos M ⟨rOfA hG, nonposB_of_A hG hN⟩

end CPBridge

#print axioms CPBridge.bridgeA_nonpos
