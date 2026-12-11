import Closure.KoebeIface

/-!
# O100 closure round, writer W4: the readers' holomorphy and conformality against the frozen charts
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

namespace W4

open Filter Topology

/-! ### The frozen charts -/

lemma dom_infty : ReaderB.chartDom (∞ : Sphere) = {x | x ≠ ((0 : ℂ) : Sphere)} := by
  simp [ReaderB.chartDom]

lemma dom_coe (c : ℂ) : ReaderB.chartDom (c : Sphere) = {x | x ≠ ∞} := by
  simp [ReaderB.chartDom]

lemma isOpen_dom (q : Sphere) : IsOpen (ReaderB.chartDom q) := by
  cases q using OnePoint.rec with
  | infty => rw [dom_infty]; exact isOpen_compl_singleton
  | coe c => rw [dom_coe]; exact isOpen_compl_singleton

lemma mem_dom (q : Sphere) : q ∈ ReaderB.chartDom q := by
  cases q using OnePoint.rec with
  | infty => simp [dom_infty]
  | coe c => simp [dom_coe]

lemma sphereInv_infty : sphereInv (∞ : Sphere) = ((0 : ℂ) : Sphere) := rfl

lemma sphereInv_coe (z : ℂ) :
    sphereInv (z : Sphere) = if z = 0 then ∞ else ((z⁻¹ : ℂ) : Sphere) := rfl

lemma sphereInv_zero : sphereInv (((0 : ℂ)) : Sphere) = ∞ := by
  simp [sphereInv_coe]

lemma sphereInv_coe_ne {z : ℂ} (hz : z ≠ 0) : sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by
  simp [sphereInv_coe, hz]

lemma finiteCoord_infty : finiteCoord (∞ : Sphere) = 0 := rfl

lemma finiteCoord_coe (z : ℂ) : finiteCoord (z : Sphere) = z := rfl

lemma chart_infty (x : Sphere) : chart ∞ x = finiteCoord (sphereInv x) := by
  simp [chart]

lemma chart_coe (c : ℂ) (x : Sphere) : chart (c : Sphere) x = finiteCoord x := by
  simp [chart]

lemma chartSymm_infty (w : ℂ) : chartSymm ∞ w = sphereInv (w : Sphere) := by
  simp [chartSymm]

lemma chartSymm_coe (c w : ℂ) : chartSymm (c : Sphere) w = (w : Sphere) := by
  simp [chartSymm]

/-- The chart at `∞` on finite points is inversion (with `0⁻¹ = 0`). -/
lemma chart_infty_comp_coe : (chart ∞ ∘ ((↑) : ℂ → Sphere)) = Inv.inv := by
  funext z
  simp only [Function.comp_apply, chart_infty, sphereInv_coe]
  by_cases hz : z = 0
  · simp [hz, finiteCoord_infty]
  · simp [hz, finiteCoord_coe]

lemma chartSymm_infty_of_ne {w : ℂ} (hw : w ≠ 0) : chartSymm ∞ w = ((w⁻¹ : ℂ) : Sphere) := by
  rw [chartSymm_infty, sphereInv_coe_ne hw]

lemma chart_chartSymm (q : Sphere) (w : ℂ) : chart q (chartSymm q w) = w := by
  cases q using OnePoint.rec with
  | infty =>
    by_cases hw : w = 0
    · subst hw
      rw [chart_infty, chartSymm_infty, sphereInv_zero, sphereInv_infty, finiteCoord_coe]
    · rw [chartSymm_infty_of_ne hw, chart_infty, sphereInv_coe_ne (inv_ne_zero hw),
        finiteCoord_coe, inv_inv]
  | coe c => rw [chartSymm_coe, chart_coe, finiteCoord_coe]

lemma chartSymm_chart (q x : Sphere) (hx : x ∈ ReaderB.chartDom q) :
    chartSymm q (chart q x) = x := by
  cases q using OnePoint.rec with
  | infty =>
    rw [dom_infty] at hx
    cases x using OnePoint.rec with
    | infty =>
      rw [chart_infty, sphereInv_infty, finiteCoord_coe, chartSymm_infty, sphereInv_zero]
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (by rw [h])
      rw [chart_infty, sphereInv_coe_ne hz, finiteCoord_coe,
        chartSymm_infty_of_ne (inv_ne_zero hz), inv_inv]
  | coe c =>
    rw [dom_coe] at hx
    cases x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rw [chart_coe, finiteCoord_coe, chartSymm_coe]

lemma chart_self_mem (p : Sphere) : chartSymm p (chart p p) = p :=
  chartSymm_chart p p (mem_dom p)

lemma tendsto_coe_inv_nhdsNE_zero :
    Tendsto (fun w : ℂ ↦ ((w⁻¹ : ℂ) : Sphere)) (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
  have h1 : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] (0 : ℂ)) (Filter.coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  exact OnePoint.tendsto_coe_infty.comp h1

lemma continuous_chartSymm (q : Sphere) : Continuous (chartSymm q) := by
  cases q using OnePoint.rec with
  | coe c =>
    have : chartSymm (c : Sphere) = ((↑) : ℂ → Sphere) := funext (chartSymm_coe c)
    rw [this]; exact OnePoint.continuous_coe
  | infty =>
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, chartSymm_infty, sphereInv_zero]
      refine tendsto_coe_inv_nhdsNE_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (chartSymm_infty_of_ne hv).symm
    · have h : (fun v : ℂ ↦ ((v⁻¹ : ℂ) : Sphere)) =ᶠ[𝓝 w] chartSymm ∞ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
        exact (chartSymm_infty_of_ne hv).symm
      exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr h

lemma continuousAt_chart (q x : Sphere) (hx : x ∈ ReaderB.chartDom q) :
    ContinuousAt (chart q) x := by
  cases q using OnePoint.rec with
  | coe c =>
    rw [dom_coe] at hx
    cases x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      rw [OnePoint.continuousAt_coe]
      have : (chart (c : Sphere) ∘ ((↑) : ℂ → Sphere)) = id := by
        funext v; simp [chart_coe, finiteCoord_coe]
      rw [this]; exact continuousAt_id
  | infty =>
    rw [dom_infty] at hx
    cases x using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', chart_infty_comp_coe, chart_infty, sphereInv_infty,
        finiteCoord_coe, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (by rw [h])
      rw [OnePoint.continuousAt_coe, chart_infty_comp_coe]
      exact continuousAt_inv₀ hz

lemma tendsto_chartSymm (p : Sphere) : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
  have h := (continuous_chartSymm p).continuousAt (x := chart p p)
  rwa [ContinuousAt, chart_self_mem] at h

/-- Continuity of `f` at `p` is enough for the local expression to land in the chart domain. -/
lemma ev_dom {f : Sphere → Sphere} {p : Sphere} (hf : ContinuousAt f p) :
    ∀ᶠ w in 𝓝 (chart p p), f (chartSymm p w) ∈ ReaderB.chartDom (f p) :=
  (hf.tendsto.comp (tendsto_chartSymm p)) ((isOpen_dom _).mem_nhds (mem_dom _))

/-- Continuity of `f` at `p` from the local expression in charts. -/
lemma continuousAt_of_local {f : Sphere → Sphere} {p : Sphere}
    (hD : ∀ᶠ w in 𝓝 (chart p p), f (chartSymm p w) ∈ ReaderB.chartDom (f p))
    (hφ : ContinuousAt (fun w ↦ chart (f p) (f (chartSymm p w))) (chart p p)) :
    ContinuousAt f p := by
  have hc : Tendsto (chart p) (𝓝 p) (𝓝 (chart p p)) := continuousAt_chart p p (mem_dom p)
  have h1 : (fun x ↦ chartSymm (f p) (chart (f p) (f (chartSymm p (chart p x))))) =ᶠ[𝓝 p] f := by
    filter_upwards [hc.eventually hD, (isOpen_dom p).mem_nhds (mem_dom p)] with x hx hxd
    rw [chartSymm_chart _ _ hxd] at hx ⊢
    rw [chartSymm_chart _ _ hx]
  have h2 : ContinuousAt (fun x ↦ chartSymm (f p) (chart (f p) (f (chartSymm p (chart p x))))) p :=
    (continuous_chartSymm _).continuousAt.comp (hφ.comp (continuousAt_chart p p (mem_dom p)))
  exact h2.congr h1

/-! ### The readers' charts -/

lemma A_chart (q x : Sphere) : ReaderA.coord (ReaderA.chartAt' q x) = chart q x := by
  cases q using OnePoint.rec with
  | infty =>
    cases x using OnePoint.rec with
    | infty => simp [ReaderA.chartAt', ReaderA.sphereInv, ReaderA.coord, chart_infty,
        sphereInv_infty, finiteCoord_coe]
    | coe z =>
      by_cases hz : z = 0
      · simp [ReaderA.chartAt', ReaderA.sphereInv, ReaderA.coord, chart_infty, sphereInv_coe, hz,
          finiteCoord_infty]
      · simp [ReaderA.chartAt', ReaderA.sphereInv, ReaderA.coord, chart_infty, sphereInv_coe, hz,
          finiteCoord_coe]
  | coe c =>
    cases x using OnePoint.rec with
    | infty => simp [ReaderA.chartAt', ReaderA.coord, chart_coe, finiteCoord_infty]
    | coe z => simp [ReaderA.chartAt', ReaderA.coord, chart_coe, finiteCoord_coe]

lemma A_chartSymm (p : Sphere) (w : ℂ) : ReaderA.chartAt' p (w : Sphere) = chartSymm p w := by
  cases p using OnePoint.rec with
  | infty =>
    rw [chartSymm_infty, sphereInv_coe]
    by_cases hw : w = 0
    · simp [ReaderA.chartAt', ReaderA.sphereInv, hw]
    · simp [ReaderA.chartAt', ReaderA.sphereInv, hw]
  | coe c => simp [ReaderA.chartAt', chartSymm_coe]

lemma B_invChart (p : Sphere) (w : ℂ) : ReaderB.invChart p w = chartSymm p w := by
  cases p using OnePoint.rec with
  | infty =>
    rw [chartSymm_infty, sphereInv_coe]
    simp [ReaderB.invChart]
  | coe c => simp [ReaderB.invChart, chartSymm_coe]

lemma getD_coe (z : ℂ) : Option.getD ((z : Sphere) : Option ℂ) 0 = z := rfl

lemma getD_infty : Option.getD ((∞ : Sphere) : Option ℂ) 0 = 0 := rfl

lemma B_coord (q x : Sphere) : ReaderB.coord q x = chart q x := by
  cases q using OnePoint.rec with
  | infty =>
    cases x using OnePoint.rec with
    | infty => simp [ReaderB.coord, chart_infty, sphereInv_infty, finiteCoord_coe]
    | coe z =>
      by_cases hz : z = 0
      · simp [ReaderB.coord, chart_infty, sphereInv_coe, hz, finiteCoord_infty, getD_coe]
      · simp [ReaderB.coord, chart_infty, sphereInv_coe, hz, finiteCoord_coe, getD_coe]
  | coe c =>
    cases x using OnePoint.rec with
    | infty => simp [ReaderB.coord, chart_coe, finiteCoord_infty, getD_infty]
    | coe z => simp [ReaderB.coord, chart_coe, finiteCoord_coe, getD_coe]

lemma C_chartSymm (p : Sphere) (w : ℂ) : ReaderC.chartAt p (w : Sphere) = chartSymm p w := by
  cases p using OnePoint.rec with
  | infty =>
    rw [chartSymm_infty, sphereInv_coe]
    simp [ReaderC.chartAt, ReaderC.inv]
  | coe c => simp [ReaderC.chartAt, chartSymm_coe]

lemma C_coordOf (p : Sphere) : ReaderC.coordOf p = chart p p := by
  cases p using OnePoint.rec with
  | infty => simp [ReaderC.coordOf, chart_infty, sphereInv_infty, finiteCoord_coe]
  | coe c => simp [ReaderC.coordOf, chart_coe, finiteCoord_coe]

lemma C_chartAt_of_mem (q y : Sphere) (hy : y ∈ ReaderB.chartDom q) :
    ReaderC.chartAt q y = ((chart q y : ℂ) : Sphere) := by
  cases q using OnePoint.rec with
  | infty =>
    rw [dom_infty] at hy
    cases y using OnePoint.rec with
    | infty => simp [ReaderC.chartAt, ReaderC.inv, chart_infty, sphereInv_infty, finiteCoord_coe]
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hy (by rw [h])
      simp [ReaderC.chartAt, ReaderC.inv, chart_infty, sphereInv_coe, hz, finiteCoord_coe]
  | coe c =>
    rw [dom_coe] at hy
    cases y using OnePoint.rec with
    | infty => exact absurd rfl hy
    | coe z => simp [ReaderC.chartAt, chart_coe, finiteCoord_coe]

lemma C_mem_of_chartAt (q y : Sphere) (z : ℂ) (h : ReaderC.chartAt q y = (z : Sphere)) :
    y ∈ ReaderB.chartDom q := by
  cases q using OnePoint.rec with
  | infty =>
    rw [dom_infty]
    intro hy
    subst hy
    simp [ReaderC.chartAt, ReaderC.inv] at h
  | coe c =>
    rw [dom_coe]
    intro hy
    subst hy
    simp [ReaderC.chartAt] at h

end W4

open W4 Filter Topology

theorem readerA_hol_of_conf {f : Sphere → Sphere} {p : Sphere} (h : IsConformalAt f p) :
    ReaderA.HolomorphicAt f p := by
  obtain ⟨hc, d, -, hd⟩ := h
  unfold ReaderA.HolomorphicAt
  simp only [A_chart, A_chartSymm]
  exact ⟨hc, hd.differentiableAt⟩

theorem holAtF_of_readerA {f : Sphere → Sphere} {p : Sphere} (h : ReaderA.HolomorphicAt f p) :
    HolAtF f p := by
  unfold ReaderA.HolomorphicAt at h
  simp only [A_chart, A_chartSymm] at h
  exact h

theorem readerB_hol_of_conf {f : Sphere → Sphere} {U : Set Sphere} {p : Sphere} (hU : IsOpen U)
    (hp : p ∈ U) (h : IsConformalAt f p) : ReaderB.HolAt f U p := by
  obtain ⟨hc, d, -, hd⟩ := h
  unfold ReaderB.HolAt
  simp only [B_invChart, B_coord]
  filter_upwards [tendsto_chartSymm p (hU.mem_nhds hp), ev_dom hc] with w h1 h2
  exact ⟨h1, h2, hd.differentiableAt⟩

theorem holAtF_of_readerB {f : Sphere → Sphere} {U : Set Sphere} {p : Sphere}
    (h : ReaderB.HolAt f U p) : HolAtF f p := by
  unfold ReaderB.HolAt at h
  simp only [B_invChart, B_coord] at h
  have hdiff := h.self_of_nhds.2.2
  exact ⟨continuousAt_of_local (h.mono fun w hw ↦ hw.2.1) hdiff.continuousAt, hdiff⟩

theorem readerC_conf_of_conf {f : Sphere → Sphere} {p : Sphere} (h : IsConformalAt f p) :
    ReaderC.IsConformalAt f p := by
  obtain ⟨hc, d, hd0, hd⟩ := h
  refine ⟨fun w ↦ chart (f p) (f (chartSymm p w)), ?_, ?_, ?_⟩
  · rw [C_coordOf]; exact hd.differentiableAt
  · rw [C_coordOf, hd.deriv]; exact hd0
  · rw [C_coordOf]
    filter_upwards [ev_dom hc] with w hw
    rw [C_chartSymm, C_chartAt_of_mem _ _ hw]

theorem conf_of_readerC_conf {f : Sphere → Sphere} {p : Sphere} (h : ReaderC.IsConformalAt f p) :
    IsConformalAt f p := by
  obtain ⟨g, hg, hg0, hev⟩ := h
  rw [C_coordOf] at hg hg0 hev
  simp only [C_chartSymm] at hev
  have hev' : ∀ᶠ w in 𝓝 (chart p p), f (chartSymm p w) ∈ ReaderB.chartDom (f p) ∧
      chart (f p) (f (chartSymm p w)) = g w := by
    filter_upwards [hev] with w hw
    have hm := C_mem_of_chartAt _ _ _ hw
    refine ⟨hm, ?_⟩
    rw [C_chartAt_of_mem _ _ hm] at hw
    exact OnePoint.coe_injective hw
  have heq : (fun w ↦ chart (f p) (f (chartSymm p w))) =ᶠ[𝓝 (chart p p)] g :=
    hev'.mono fun w hw ↦ hw.2
  have hφ : HasDerivAt (fun w ↦ chart (f p) (f (chartSymm p w))) (deriv g (chart p p))
      (chart p p) := hg.hasDerivAt.congr_of_eventuallyEq heq
  exact ⟨continuousAt_of_local (hev'.mono fun w hw ↦ hw.1) hφ.continuousAt, deriv g (chart p p),
    hg0, hφ⟩

end KoebeClosure
