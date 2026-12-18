import Closure.CPBridgeA

/-!
# O143 closures, run 2026-12-18T2227Z: readers A and B modulo the forward (no-conjugate-points) bridges only

The 2026-12-03 closures (`runs/2026-12-03T0828Z/O/conjpoints/closure/Closure.lean`) rested on two named
bridges per reader. The backward ones (`BridgeA_nonpos`, `BridgeB_nonpos`: reader-side nonpositive
curvature ⇒ frozen) are now theorems (`CPBridge.bridgeA_nonpos`, `CPBridge.bridgeB_nonpos`, from OpenAI's
library at the pin). What remains open is the forward direction only: a frozen metric without
conjugate points yields a reader metric without conjugate points (`BridgeA_noConj`, `BridgeB_noConj`,
restated here verbatim against OpenAI's library). The orientation transport (`det_transport`,
`orient_A`, `orient_B`) is copied from the 2026-12-03 closure.
-/

open scoped ContDiff Manifold Topology
open Set

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace CPBridge

open OAI.ThreeManifold

section Orient
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

theorem det_transport (hO : OrientedAtlas (M := M)) {c d : OpenPartialHomeomorph M E3}
    (hc : c ∈ atlas E3 M) (hd : d ∈ atlas E3 M) (y : EE)
    (hy : Lin.symm y ∈ c.target) (hy' : c.symm (Lin.symm y) ∈ d.source) :
    0 < LinearMap.det (fderiv ℝ (fun z => (d ≫ₕ Lh) ((c ≫ₕ Lh).symm z)) y).toLinearMap := by
  have hf : (fun z => (d ≫ₕ Lh) ((c ≫ₕ Lh).symm z)) = (Lin ∘ (d ∘ c.symm)) ∘ Lin.symm := rfl
  rw [hf, Lin.symm.comp_right_fderiv, Lin.comp_fderiv]
  have h := hO c d hc hd _ hy hy'
  rw [← LinearMap.det_conj (fderiv ℝ (d ∘ c.symm) (Lin.symm y)).toLinearMap Lin.toLinearEquiv]
    at h
  exact h

variable [IsManifold I3 ∞ M]

theorem orient_A (hO : OrientedAtlas (M := M)) :
    letI := euclCharts M; ReaderA.ConjPoints.IsOrientable M := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  refine ⟨atlas EE M, StructureGroupoid.subset_maximalAtlas _, fun x => ⟨chartAt EE x,
    chart_mem_atlas EE x, mem_chart_source EE x⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy hy'
  have h := (mem_Lh_trans_source c d y).1 (by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hy, hy'⟩)
  exact det_transport hO hc hd y h.1 h.2

theorem orient_B (hO : OrientedAtlas (M := M)) :
    letI := euclCharts M; haveI := euclCharts_isManifold (M := M);
    ReaderB.Conj.IsOrientable M := by
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  refine ⟨atlas EE M, fun e he => IsManifold.subset_maximalAtlas he, fun x => ⟨chartAt EE x,
    chart_mem_atlas EE x, mem_chart_source EE x⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy
  have h := (mem_Lh_trans_source c d y).1 hy
  exact det_transport hO hc hd y h.1 h.2

end Orient

/-- Forward bridge, reader A (verbatim from the 2026-12-03 closure): still OPEN. -/
def BridgeA_noConj : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M), NoConjugatePoints g →
    letI := euclCharts M
    ∃ G : ReaderA.ConjPoints.MetricCoords M,
      ReaderA.ConjPoints.IsSmoothMetric G ∧ ReaderA.ConjPoints.NoConjugatePoints G

/-- Forward bridge, reader B (verbatim from the 2026-12-03 closure): still OPEN. -/
def BridgeB_noConj : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (g : SmoothMetric M), NoConjugatePoints g →
    letI := euclCharts M
    haveI := euclCharts_isManifold (M := M)
    ∃ h : ReaderB.Conj.RMetric M, ReaderB.Conj.NoConjugatePoints h

/-- Backward bridge, reader A, restated verbatim from the 2026-12-03 closure (where its docstring
called it a "missing bridge"); proved below. -/
def BridgeA_nonpos : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
    (letI := euclCharts M
     ∃ G : ReaderA.ConjPoints.MetricCoords M,
      ReaderA.ConjPoints.IsSmoothMetric G ∧ ReaderA.ConjPoints.NonposCurv G) →
    ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g

/-- Backward bridge, reader B, restated verbatim; proved below. -/
def BridgeB_nonpos : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M],
    (letI := euclCharts M
     haveI := euclCharts_isManifold (M := M)
     ∃ h : ReaderB.Conj.RMetric M, ReaderB.Conj.NonposCurv h) →
    ∃ g : SmoothMetric M, NonpositiveSectionalCurvature g

theorem BridgeA_nonpos_proved : BridgeA_nonpos := bridgeA_nonpos

theorem BridgeB_nonpos_proved : BridgeB_nonpos := bridgeB_nonpos

theorem closure_A_reading_thm_main (hF : BridgeA_noConj) :
    type_of% @ReaderA.ConjPoints.reading_thm_main := by
  obtain ⟨M, top, _, _, _, _, charts, smooth, hO, ⟨g, hg⟩, hneg⟩ := main_theorem
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  exact ⟨M, top, euclCharts M, ⟨euclCharts_isManifold, inferInstance, inferInstance,
    inferInstance, inferInstance, orient_A hO⟩, hF M g hg, fun h => hneg (bridgeA_nonpos M h)⟩

theorem closure_A_reading_abstract_conjpoints (hF : BridgeA_noConj) :
    type_of% @ReaderA.ConjPoints.reading_abstract_conjpoints :=
  closure_A_reading_thm_main hF

theorem closure_B_reading_thm_main (hF : BridgeB_noConj) :
    type_of% @ReaderB.Conj.reading_thm_main := by
  obtain ⟨M, top, _, _, _, _, charts, smooth, hO, ⟨g, hg⟩, hneg⟩ := main_theorem
  letI := euclCharts M
  haveI := euclCharts_isManifold (M := M)
  exact ⟨M, top, euclCharts M, euclCharts_isManifold, inferInstance, inferInstance,
    inferInstance, inferInstance, orient_B hO, hF M g hg, fun h => hneg (bridgeB_nonpos M h)⟩

theorem closure_B_reading_abstract (hF : BridgeB_noConj) :
    type_of% @ReaderB.Conj.reading_abstract := by
  obtain ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, h7⟩ := closure_B_reading_thm_main hF
  exact ⟨M, t, c, hm, h1, h2, h3, h4, h5, h6, fun h hh => h7 ⟨h, hh⟩⟩

end CPBridge

#print axioms CPBridge.bridgeB_nonpos
#print axioms CPBridge.bridgeA_nonpos
#print axioms CPBridge.closure_A_reading_thm_main
#print axioms CPBridge.closure_A_reading_abstract_conjpoints
#print axioms CPBridge.closure_B_reading_thm_main
#print axioms CPBridge.closure_B_reading_abstract
