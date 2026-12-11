import Closure.KoebeIface
import Closure.KoebeW1

/-!
# O100 closure round, writer W3: a holomorphic bijection between open sets of the sphere is a
frozen conformal equivalence

Holomorphic in the frozen charts (`HolAtF`) at every point of an open `U`, and a bijection of `U`
onto an open `V`, gives the frozen `IsConformalEquivalence`: nonzero derivative everywhere
(`deriv_ne_zero_of_injOn`, writer W1) and an inverse that is conformal on `V`.
-/

namespace KoebeClosure.W3

open OAI.CircleDomainRigidity
open scoped OnePoint Topology
open Filter Set

open Classical in
/-- The one point of the sphere outside the domain of the frozen chart centred at `p`. -/
noncomputable def pole (p : Sphere) : Sphere := if p = ∞ then ((0 : ℂ) : Sphere) else ∞

lemma pole_ne (p : Sphere) : p ≠ pole p := by
  induction p using OnePoint.rec <;> simp [pole]

lemma chartSymm_ne_pole (p : Sphere) (z : ℂ) : chartSymm p z ≠ pole p := by
  induction p using OnePoint.rec
  · by_cases hz : z = 0 <;> simp [chartSymm, pole, sphereInv, hz]
  · simp [chartSymm, pole]

lemma chart_chartSymm (p : Sphere) (z : ℂ) : chart p (chartSymm p z) = z := by
  induction p using OnePoint.rec
  · by_cases hz : z = 0 <;> simp [chart, chartSymm, sphereInv, finiteCoord, hz]
  · simp [chart, chartSymm, finiteCoord]

lemma chartSymm_chart {p x : Sphere} (hx : x ≠ pole p) : chartSymm p (chart p x) = x := by
  induction p using OnePoint.rec with
  | infty =>
    induction x using OnePoint.rec with
    | infty => simp [chart, chartSymm, sphereInv, finiteCoord]
    | coe z =>
      have hz : z ≠ 0 := by simpa [pole] using hx
      simp [chart, chartSymm, sphereInv, finiteCoord, hz]
  | coe a =>
    induction x using OnePoint.rec with
    | infty => simp [pole] at hx
    | coe z => simp [chart, chartSymm, finiteCoord]

lemma chart_coe_comp (a : ℂ) : chart (a : Sphere) ∘ ((↑) : ℂ → Sphere) = id := by
  funext z; simp [chart, finiteCoord]

lemma chart_infty_comp : chart ∞ ∘ ((↑) : ℂ → Sphere) = Inv.inv := by
  funext z; by_cases hz : z = 0 <;> simp [chart, sphereInv, finiteCoord, hz]

lemma continuous_chartSymm (p : Sphere) : Continuous (chartSymm p) := by
  induction p using OnePoint.rec with
  | coe a =>
    have : chartSymm (a : Sphere) = ((↑) : ℂ → Sphere) := by funext z; simp [chartSymm]
    rw [this]; exact OnePoint.continuous_coe
  | infty =>
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have h0 : chartSymm ∞ 0 = ∞ := by simp [chartSymm, sphereInv]
      rw [ContinuousAt, h0, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun w : ℂ ↦ ((w⁻¹ : ℂ) : Sphere)) (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
          have := OnePoint.tendsto_coe_infty.comp
            ((tendsto_inv₀_nhdsNE_zero (α := ℂ)).trans_eq
              (by rw [Metric.cobounded_eq_cocompact, coclosedCompact_eq_cocompact]))
          exact this
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp [chartSymm, sphereInv, show w ≠ 0 from hw]
      · simpa [h0] using tendsto_pure_nhds (chartSymm ∞) (0 : ℂ)
    · have h1 : ContinuousAt (fun w : ℂ ↦ ((w⁻¹ : ℂ) : Sphere)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      simp [chartSymm, sphereInv, show w ≠ 0 from hw]

lemma continuousAt_chart {p x : Sphere} (hx : x ≠ pole p) : ContinuousAt (chart p) x := by
  induction p using OnePoint.rec with
  | coe a =>
    induction x using OnePoint.rec with
    | infty => simp [pole] at hx
    | coe z =>
      rw [OnePoint.continuousAt_coe, chart_coe_comp]; exact continuousAt_id
  | infty =>
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', chart_infty_comp, coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      have h : chart ∞ ∞ = 0 := by simp [chart, sphereInv, finiteCoord]
      rw [h]; exact tendsto_inv₀_cobounded
    | coe z =>
      have hz : z ≠ 0 := by simpa [pole] using hx
      rw [OnePoint.continuousAt_coe, chart_infty_comp]; exact continuousAt_inv₀ hz

/-- The chart changes are holomorphic where both charts are defined. -/
lemma diffAt_trans {a b x : Sphere} (hxa : x ≠ pole a) (hxb : x ≠ pole b) :
    DifferentiableAt ℂ (fun z ↦ chart a (chartSymm b z)) (chart b x) := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => simp only [chart_chartSymm]; exact differentiableAt_id
    | coe b =>
      induction x using OnePoint.rec with
      | infty => simp [pole] at hxb
      | coe z =>
        have hz : z ≠ 0 := by simpa [pole] using hxa
        have : (fun w ↦ chart ∞ (chartSymm (b : Sphere) w)) = Inv.inv := by
          funext w; by_cases hw : w = 0 <;> simp [chart, chartSymm, sphereInv, finiteCoord, hw]
        rw [this]
        have hc : chart (b : Sphere) (z : Sphere) = z := by simp [chart, finiteCoord]
        rw [hc]; exact differentiableAt_inv_iff.2 hz
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      induction x using OnePoint.rec with
      | infty => simp [pole] at hxa
      | coe z =>
        have hz : z ≠ 0 := by simpa [pole] using hxb
        have : (fun w ↦ chart (a : Sphere) (chartSymm ∞ w)) = Inv.inv := by
          funext w; by_cases hw : w = 0 <;> simp [chart, chartSymm, sphereInv, finiteCoord, hw]
        rw [this]
        have hc : chart ∞ (z : Sphere) = z⁻¹ := by simp [chart, sphereInv, finiteCoord, hz]
        rw [hc]; exact differentiableAt_inv_iff.2 (inv_ne_zero hz)
    | coe b =>
      have : (fun w ↦ chart (a : Sphere) (chartSymm (b : Sphere) w)) = id := by
        funext w; simp [chart, chartSymm, finiteCoord]
      rw [this]; exact differentiableAt_id

section Main

variable {f : Sphere → Sphere}

/-- The local expression of `f` in arbitrary frozen charts `a` (source) and `b` (target) is
holomorphic at `chart a x` when `f` is holomorphic at `x` and both charts are defined there. -/
lemma diffAt_local {a b x : Sphere} (hx : HolAtF f x) (hxa : x ≠ pole a) (hfxb : f x ≠ pole b) :
    DifferentiableAt ℂ (fun z ↦ chart b (f (chartSymm a z))) (chart a x) := by
  have h1 : DifferentiableAt ℂ (fun z ↦ chart x (chartSymm a z)) (chart a x) :=
    diffAt_trans (pole_ne x) hxa
  have h2 : DifferentiableAt ℂ (fun z ↦ chart (f x) (f (chartSymm x z)))
      ((fun z ↦ chart x (chartSymm a z)) (chart a x)) := by
    simp only [chartSymm_chart hxa]; exact hx.2
  have h3 : DifferentiableAt ℂ (fun z ↦ chart b (chartSymm (f x) z))
      ((fun z ↦ chart (f x) (f (chartSymm x z)))
        ((fun z ↦ chart x (chartSymm a z)) (chart a x))) := by
    simp only [chartSymm_chart hxa, chartSymm_chart (pole_ne x)]
    exact diffAt_trans hfxb (pole_ne (f x))
  have hcomp := h3.comp (chart a x) (h2.comp (chart a x) h1)
  refine hcomp.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (chartSymm a) (chart a x) := (continuous_chartSymm a).continuousAt
  have hc' : ContinuousAt (fun z ↦ f (chartSymm a z)) (chart a x) :=
    hx.1.comp_of_eq hc (chartSymm_chart hxa)
  have e1 : ∀ᶠ z in 𝓝 (chart a x), chartSymm a z ≠ pole x :=
    hc.eventually_ne (by rw [chartSymm_chart hxa]; exact pole_ne x)
  have e2 : ∀ᶠ z in 𝓝 (chart a x), f (chartSymm a z) ≠ pole (f x) :=
    hc'.eventually_ne (by simp only [chartSymm_chart hxa]; exact pole_ne (f x))
  filter_upwards [e1, e2] with z hz1 hz2
  simp only [Function.comp_def, chartSymm_chart hz1, chartSymm_chart hz2]

/-- The neighbourhood of `chart p p` on which the local expression of `f` at `p` is studied. -/
def W (f : Sphere → Sphere) (U : Set Sphere) (p : Sphere) : Set ℂ :=
  {z | chartSymm p z ∈ U ∧ f (chartSymm p z) ≠ pole (f p)}

variable {U : Set Sphere}

lemma isOpen_W (hU : IsOpen U) (hcont : ContinuousOn f U) (p : Sphere) : IsOpen (W f U p) := by
  have : IsOpen (U ∩ f ⁻¹' {pole (f p)}ᶜ) :=
    hcont.isOpen_inter_preimage hU isOpen_compl_singleton
  exact this.preimage (continuous_chartSymm p)

lemma mem_W {p : Sphere} (hp : p ∈ U) : chart p p ∈ W f U p := by
  refine ⟨?_, ?_⟩
  · rw [chartSymm_chart (pole_ne p)]; exact hp
  · rw [chartSymm_chart (pole_ne p)]; exact pole_ne _

lemma diffOn_W (hhol : ∀ p ∈ U, HolAtF f p) (p : Sphere) :
    DifferentiableOn ℂ (fun z ↦ chart (f p) (f (chartSymm p z))) (W f U p) := by
  intro z hz
  have := diffAt_local (a := p) (b := f p) (hhol _ hz.1) (chartSymm_ne_pole p z) hz.2
  rw [chart_chartSymm] at this
  exact this.differentiableWithinAt

lemma injOn_W (hinj : InjOn f U) (p : Sphere) :
    InjOn (fun z ↦ chart (f p) (f (chartSymm p z))) (W f U p) := by
  intro z1 h1 z2 h2 h
  have h' : f (chartSymm p z1) = f (chartSymm p z2) := by
    have := congrArg (chartSymm (f p)) h
    simpa only [chartSymm_chart h1.2, chartSymm_chart h2.2] using this
  have := congrArg (chart p) (hinj h1.1 h2.1 h')
  simpa only [chart_chartSymm] using this

lemma deriv_ne (hU : IsOpen U) (hcont : ContinuousOn f U) (hinj : InjOn f U)
    (hhol : ∀ p ∈ U, HolAtF f p) {p : Sphere} (hp : p ∈ U) :
    deriv (fun z ↦ chart (f p) (f (chartSymm p z))) (chart p p) ≠ 0 :=
  deriv_ne_zero_of_injOn (isOpen_W hU hcont p) (diffOn_W hhol p) (injOn_W hinj p) (mem_W hp)

lemma hasStrictDerivAt_local (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hhol : ∀ p ∈ U, HolAtF f p) {p : Sphere} (hp : p ∈ U) :
    HasStrictDerivAt (fun z ↦ chart (f p) (f (chartSymm p z)))
      (deriv (fun z ↦ chart (f p) (f (chartSymm p z))) (chart p p)) (chart p p) :=
  ((diffOn_W hhol p).analyticAt ((isOpen_W hU hcont p).mem_nhds (mem_W hp))).hasStrictDerivAt

lemma isConformalAt (hU : IsOpen U) (hcont : ContinuousOn f U) (hinj : InjOn f U)
    (hhol : ∀ p ∈ U, HolAtF f p) {p : Sphere} (hp : p ∈ U) : IsConformalAt f p :=
  ⟨(hhol p hp).1, _, deriv_ne hU hcont hinj hhol hp,
    (hasStrictDerivAt_local hU hcont hhol hp).hasDerivAt⟩

/-- Open mapping in the charts: `f` maps every neighbourhood of `p` onto a neighbourhood of
`f p`. -/
lemma nhds_le_map (hU : IsOpen U) (hcont : ContinuousOn f U) (hinj : InjOn f U)
    (hhol : ∀ p ∈ U, HolAtF f p) {p : Sphere} (hp : p ∈ U) : 𝓝 (f p) ≤ map f (𝓝 p) := by
  set φ : ℂ → ℂ := fun z ↦ chart (f p) (f (chartSymm p z)) with hφ
  have hmap : map φ (𝓝 (chart p p)) = 𝓝 (φ (chart p p)) :=
    (hasStrictDerivAt_local hU hcont hhol hp).map_nhds_eq (deriv_ne hU hcont hinj hhol hp)
  have hφp : φ (chart p p) = chart (f p) (f p) := by
    simp only [hφ, chartSymm_chart (pole_ne p)]
  have s1 : 𝓝 (f p) ≤ map (chartSymm (f p)) (𝓝 (chart (f p) (f p))) := by
    have hc : ContinuousAt (chart (f p)) (f p) := continuousAt_chart (pole_ne (f p))
    calc 𝓝 (f p) = map (chartSymm (f p) ∘ chart (f p)) (𝓝 (f p)) := by
          have heq : chartSymm (f p) ∘ chart (f p) =ᶠ[𝓝 (f p)] id := by
            filter_upwards [isOpen_compl_singleton.mem_nhds (pole_ne (f p))] with y hy
            exact chartSymm_chart hy
          rw [Filter.map_congr heq, Filter.map_id]
      _ = map (chartSymm (f p)) (map (chart (f p)) (𝓝 (f p))) := map_map.symm
      _ ≤ map (chartSymm (f p)) (𝓝 (chart (f p) (f p))) := map_mono hc
  have s2 : 𝓝 (chart p p) ≤ map (chart p) (𝓝 p) := by
    have hc : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
      have := (continuous_chartSymm p).continuousAt (x := chart p p)
      rwa [ContinuousAt, chartSymm_chart (pole_ne p)] at this
    calc 𝓝 (chart p p) = map (chart p ∘ chartSymm p) (𝓝 (chart p p)) := by
          rw [show chart p ∘ chartSymm p = id from funext (chart_chartSymm p), map_id]
      _ = map (chart p) (map (chartSymm p) (𝓝 (chart p p))) := map_map.symm
      _ ≤ map (chart p) (𝓝 p) := map_mono hc
  have s3 : map f (𝓝 p) = map (chartSymm (f p) ∘ φ ∘ chart p) (𝓝 p) := by
    apply Filter.map_congr
    have e2 : ∀ᶠ y in 𝓝 p, f y ≠ pole (f p) := (hhol p hp).1.eventually_ne (pole_ne (f p))
    filter_upwards [isOpen_compl_singleton.mem_nhds (pole_ne p), e2] with y hy1 hy2
    simp only [hφ, Function.comp_def, chartSymm_chart hy1, chartSymm_chart hy2]
  calc 𝓝 (f p) ≤ map (chartSymm (f p)) (𝓝 (chart (f p) (f p))) := s1
    _ = map (chartSymm (f p)) (map φ (𝓝 (chart p p))) := by rw [hmap, hφp]
    _ ≤ map (chartSymm (f p)) (map φ (map (chart p) (𝓝 p))) := map_mono (map_mono s2)
    _ = map f (𝓝 p) := by rw [s3, map_map, map_map]; rfl

/-- A left inverse of an open-at-`p` map is continuous at `f p`. -/
lemma continuousAt_of_leftInv {g : Sphere → Sphere} (hU : IsOpen U)
    (hgf : ∀ z ∈ U, g (f z) = z) {p : Sphere} (hp : p ∈ U) (hle : 𝓝 (f p) ≤ map f (𝓝 p)) :
    ContinuousAt g (f p) := by
  rw [ContinuousAt, hgf p hp]
  intro N hN
  refine hle (show g ⁻¹' N ∈ map f (𝓝 p) from ?_)
  rw [mem_map]
  filter_upwards [hN, hU.mem_nhds hp] with x hx hxU
  show g (f x) ∈ N
  rw [hgf x hxU]; exact hx

lemma isConformalAt_inv {V : Set Sphere} {g : Sphere → Sphere} (hU : IsOpen U) (hV : IsOpen V)
    (hcont : ContinuousOn f U) (hinj : InjOn f U) (hhol : ∀ p ∈ U, HolAtF f p)
    (hgf : ∀ z ∈ U, g (f z) = z) (hfg : ∀ w ∈ V, f (g w) = w) {p : Sphere} (hp : p ∈ U)
    (hfp : f p ∈ V) : IsConformalAt g (f p) := by
  have hgc : ContinuousAt g (f p) :=
    continuousAt_of_leftInv hU hgf hp (nhds_le_map hU hcont hinj hhol hp)
  have hgp : g (f p) = p := hgf p hp
  refine ⟨hgc, ?_⟩
  rw [hgp]
  set φ : ℂ → ℂ := fun z ↦ chart (f p) (f (chartSymm p z)) with hφ
  set ψ : ℂ → ℂ := fun w ↦ chart p (g (chartSymm (f p) w)) with hψ
  have hψc : ContinuousAt ψ (chart (f p) (f p)) := by
    have h1 : ContinuousAt (fun w ↦ g (chartSymm (f p) w)) (chart (f p) (f p)) :=
      hgc.comp_of_eq (continuous_chartSymm (f p)).continuousAt
        (chartSymm_chart (pole_ne (f p)))
    exact (continuousAt_chart (pole_ne p)).comp_of_eq h1
      (by simp only [chartSymm_chart (pole_ne (f p)), hgp])
  have hψp : ψ (chart (f p) (f p)) = chart p p := by
    simp only [hψ, chartSymm_chart (pole_ne (f p)), hgp]
  have hd : HasDerivAt φ (deriv φ (chart p p)) (ψ (chart (f p) (f p))) := by
    rw [hψp]; exact (hasStrictDerivAt_local hU hcont hhol hp).hasDerivAt
  have hinv : ∀ᶠ y in 𝓝 (chart (f p) (f p)), φ (ψ y) = y := by
    have hcs : ContinuousAt (chartSymm (f p)) (chart (f p) (f p)) :=
      (continuous_chartSymm (f p)).continuousAt
    have e1 : ∀ᶠ y in 𝓝 (chart (f p) (f p)), chartSymm (f p) y ∈ V := by
      apply hcs.preimage_mem_nhds
      rw [chartSymm_chart (pole_ne (f p))]; exact hV.mem_nhds hfp
    have h1 : ContinuousAt (fun w ↦ g (chartSymm (f p) w)) (chart (f p) (f p)) :=
      hgc.comp_of_eq hcs (chartSymm_chart (pole_ne (f p)))
    have e2 : ∀ᶠ y in 𝓝 (chart (f p) (f p)), g (chartSymm (f p) y) ≠ pole p :=
      h1.eventually_ne (by simp only [chartSymm_chart (pole_ne (f p)), hgp]; exact pole_ne p)
    filter_upwards [e1, e2] with y hy1 hy2
    simp only [hφ, hψ, chartSymm_chart hy2, hfg _ hy1, chart_chartSymm]
  exact ⟨_, inv_ne_zero (deriv_ne hU hcont hinj hhol hp),
    HasDerivAt.of_local_left_inverse hψc hd (deriv_ne hU hcont hinj hhol hp) hinv⟩

end Main

end KoebeClosure.W3

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

theorem conformalEquivalence_of_holAtF {U V : Set Sphere} {f : Sphere → Sphere}
    (hU : IsOpen U) (hV : IsOpen V) (hf : Set.BijOn f U V) (hhol : ∀ p ∈ U, HolAtF f p) :
    IsConformalEquivalence f U V := by
  have hcont : ContinuousOn f U := fun x hx ↦ (hhol x hx).1.continuousWithinAt
  have hinj : Set.InjOn f U := hf.injOn
  have hgf : ∀ z ∈ U, Function.invFunOn f U (f z) = z := fun z hz ↦ hinj.leftInvOn_invFunOn hz
  have hfg : ∀ w ∈ V, f (Function.invFunOn f U w) = w :=
    fun w hw ↦ hf.surjOn.rightInvOn_invFunOn hw
  refine ⟨fun p hp ↦ W3.isConformalAt hU hcont hinj hhol hp, hf.mapsTo,
    Function.invFunOn f U, ?_, hf.surjOn.mapsTo_invFunOn, hgf, hfg⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := hf.surjOn hq
  exact W3.isConformalAt_inv hU hV hcont hinj hhol hgf hfg hp hq

end KoebeClosure

