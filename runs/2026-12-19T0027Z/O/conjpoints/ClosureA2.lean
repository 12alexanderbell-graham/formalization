import Closure.CPForwardA2

/-!
# O143 reader A's sentence "nonpositive sectional curvature implies no conjugate points" closed

Run 2026-12-19T0027Z. Reader A's `reading_nonpos_implies_noConj` is stated for any manifold modelled
on `EuclideanSpace ℝ (Fin 3)` with a reader-A coordinate metric. (1) `fCharts`: the frozen charted
structure (model `Fin 3 → ℝ`) of such a manifold, with `IsManifold I3 ∞`, whose transported atlas
`euclCharts` is the original one (`euclCharts_fCharts`). (2) For a reader-A metric `G`, the frozen
metric `gOf (rOfA hG)` of the backward bridge agrees with `G` on every frozen atlas chart
(`agrees_rOfA`, from both tensor laws). (3) OpenAI's library proves nonpositive curvature ⇒ no
conjugate points (`RiemannianCoordinates.noConjugatePoints_of_nonpositive`); the backward bridge gives
the frozen curvature sign (`nonposB_of_A`, `nonposAt`) and `noConj_of_agrees` brings the conclusion
back to reader A.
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

section AgreeR
attribute [local instance] euclCharts euclCharts_isManifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
variable {G : ReaderA.ConjPoints.MetricCoords M}

/-- The frozen metric of the backward bridge agrees with reader A's metric on every frozen chart. -/
theorem agrees_rOfA (hG : ReaderA.ConjPoints.IsSmoothMetric G) : Agrees (gOf (rOfA hG)) G := by
  intro c hc x hx
  ext i j
  set p := c.symm x with hp
  set c0 := chartAt E3 p with hc0
  have hp0 : p ∈ c0.source := mem_chart_source E3 p
  have hz0 : c0 p ∈ c0.target := c0.map_source hp0
  have hF : metricMatrix (gOf (rOfA hG)) c x i j =
      ∑ a, ∑ b, G (chartAt EE p) (Lin (c0 p)) a b *
        (fderiv ℝ (c0 ∘ c.symm) x (basisVector i)) a * (fderiv ℝ (c0 ∘ c.symm) x (basisVector j)) b := by
    have h1 := RiemannianCoordinates.chart_metric_transform (gOf (rOfA hG)) hc
      (chart_mem_atlas E3 p) hx hp0 (basisVector i) (basisVector j)
    rw [show metricMatrix (gOf (rOfA hG)) c x i j = RiemannianCoordinates.chartBilin
      (gOf (rOfA hG)) c x (basisVector i) (basisVector j) from rfl, h1, chartBilin_expand]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [metricMatrix_eq (rOfA hG) p hz0 a b]
    rw [show ReaderB.Conj.comp (rOfA hG).g p (Lin (c0 p)) a b = G (chartAt EE p) (Lin (c0 p)) a b
      from comp_hgA hG p (chartEE_target hz0) a b]
  have hR : G (c ≫ₕ Lh) (Lin x) i j =
      ∑ a, ∑ b, G (chartAt EE p) (Lin (c0 p)) a b *
        (fderiv ℝ (c0 ∘ c.symm) x (basisVector i)) a * (fderiv ℝ (c0 ∘ c.symm) x (basisVector j)) b := by
    have hy : Lin x ∈ (c ≫ₕ Lh).target :=
      (mem_trans_Lh_target c _).2 (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hx)
    have hy' : (c ≫ₕ Lh).symm (Lin x) ∈ (chartAt EE p).source := by
      show (c ≫ₕ Lh).symm (Lin x) ∈ (c0 ≫ₕ Lh).source
      rw [trans_Lh_source]; simpa [Lh] using hp0
    have h2 := hG.compat (c ≫ₕ Lh) ⟨c, hc, rfl⟩ (chartAt EE p) (chart_mem_atlas EE p) (Lin x) hy hy'
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [bil_single] at h2
    have htr : ReaderA.ConjPoints.trans (c ≫ₕ Lh) (chartAt EE p) = Lin ∘ (c0 ∘ c.symm) ∘ Lin.symm :=
      rfl
    rw [h2, htr, fderiv_conj, fderiv_conj, ← Lin_basis i, ← Lin_basis j]
    simp only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
    unfold ReaderA.ConjPoints.bil
    simp only [Lin_apply]
    rfl
  rw [hR, hF]

end AgreeR

/-! ## The frozen charted structure of a manifold modelled on `EuclideanSpace ℝ (Fin 3)` -/

/-- Frozen charts (model `Fin 3 → ℝ`) from charts modelled on `EuclideanSpace ℝ (Fin 3)`. -/
@[reducible] noncomputable def fCharts (M : Type) [TopologicalSpace M] [ChartedSpace EE M] :
    ChartedSpace E3 M where
  atlas := (fun e => e ≫ₕ Lh.symm) '' atlas EE M
  chartAt x := chartAt EE x ≫ₕ Lh.symm
  mem_chart_source x := by simp [Lh]
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ x, rfl⟩

section FCharts
variable {M : Type} [TopologicalSpace M]

theorem trans_Lh_cancel (e : OpenPartialHomeomorph M EE) : (e ≫ₕ Lh.symm) ≫ₕ Lh = e :=
  OpenPartialHomeomorph.ext _ _ (fun x => by simp [Lh]) (fun x => by simp [Lh])
    (by simp [Lh, OpenPartialHomeomorph.trans_source])

theorem euclCharts_fCharts (inst : ChartedSpace EE M) :
    @euclCharts M _ (@fCharts M _ inst) = inst := by
  cases inst with
  | mk A ch h1 h2 =>
    simp only [euclCharts, fCharts]
    congr 1
    · show (fun c => c ≫ₕ Lh) '' ((fun e => e ≫ₕ Lh.symm) '' A) = A
      rw [Set.image_image]; simp [trans_Lh_cancel]
    · funext x; exact trans_Lh_cancel _

theorem mem_Lhs_trans_source [ChartedSpace EE M] (e d : OpenPartialHomeomorph M EE) (y : E3) :
    y ∈ ((e ≫ₕ Lh.symm).symm ≫ₕ (d ≫ₕ Lh.symm)).source ↔
      Lin y ∈ e.target ∧ e.symm (Lin y) ∈ d.source := by
  simp [Lh, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target]

theorem fCharts_isManifold [ChartedSpace EE M] [IsManifold (𝓡 3) ∞ M] :
    @IsManifold ℝ _ E3 _ _ E3 _ I3 ∞ M _ (fCharts M) := by
  letI := fCharts M
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨d, hd, rfl⟩
  have hT : ContDiffOn ℝ ∞ (e.symm ≫ₕ d) (e.symm ≫ₕ d).source := by
    have hcd : e.symm ≫ₕ d ∈ contDiffGroupoid ∞ (𝓡 3) := HasGroupoid.compatible he hd
    have := (mem_groupoid_of_pregroupoid.mp hcd).1
    simpa [contDiffPregroupoid] using this
  have h2 : ContDiffOn ℝ ∞ (Lin.symm ∘ (d ∘ e.symm) ∘ Lin) (Lin ⁻¹' (e.symm ≫ₕ d).source) :=
    Lin.symm.contDiff.comp_contDiffOn (hT.comp Lin.contDiff.contDiffOn (fun x hx => hx))
  refine h2.congr_mono (fun y _ => ?_) (fun y hy => ?_)
  · rfl
  · have hy' : y ∈ ((e ≫ₕ Lh.symm).symm ≫ₕ (d ≫ₕ Lh.symm)).source := by simpa using hy.1
    rw [mem_Lhs_trans_source] at hy'
    simpa [OpenPartialHomeomorph.trans_source] using hy'

end FCharts

/-- The sentence for manifolds whose reader charts are transported frozen charts. -/
theorem nonpos_noConj_frozen (M : Type) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] (G : ReaderA.ConjPoints.MetricCoords M) :
    letI := euclCharts M
    ReaderA.ConjPoints.IsSmoothMetric G → ReaderA.ConjPoints.NonposCurv G →
      ReaderA.ConjPoints.NoConjugatePoints G := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  intro hG hK
  exact noConj_of_agrees (agrees_rOfA hG)
    (RiemannianCoordinates.noConjugatePoints_of_nonpositive _
      (nonpos_of_nonposAt _ (nonposAt (rOfA hG) (nonposB_of_A hG hK))))

/-- **Reader A's sentence "nonpositive sectional curvature implies no conjugate points", closed.** -/
theorem closure_A_reading_nonpos_implies_noConj :
    type_of% @ReaderA.ConjPoints.reading_nonpos_implies_noConj := by
  intro M _ inst hM G hG hK
  letI F : ChartedSpace E3 M := fCharts M
  haveI : IsManifold I3 ∞ M := fCharts_isManifold
  have e : @euclCharts M _ F = inst := euclCharts_fCharts inst
  revert hG hK
  rw [← e]
  exact nonpos_noConj_frozen M G

end CPBridge

#print axioms CPBridge.closure_A_reading_nonpos_implies_noConj
