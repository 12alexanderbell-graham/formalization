import Closure.Elasticity

/-!
# The two domain bridges of the elasticity closure (run 2026-12-03T2028Z, target O, family O140)

`bridgeA_domain : ClosureElasticity.BridgeA_domain` and
`bridgeB_domain : ClosureElasticity.BridgeB_domain`.

* Generic step (`exists_chart`): two maps `f, g : X → X`, smooth on open sets `s, t`, mapping
  `s` into `t` and `t` into `s` and mutually inverse there, form a frozen
  `OpenPartialHomeomorph` with source `s`, target `t`.
* Reader B: the flattening chart `φ` with left inverse `ψ` on `U` is injective on `U`, `ψ` maps
  `V = φ '' U` into `U` and inverts `φ` on `V`; transport by `eB` and compose with `y ↦ -y`
  (reader B's half-space is `y 0 < 0`, the frozen one `0 < e y 0`).
* Reader A: the global shear `y ↦ (g (w 0, w 1) - w 2, w 0, w 1)`, `w = R (y - p)`, with explicit
  inverse `z ↦ p + R⁻¹ (z 1, z 2, g (z 1, z 2) - z 0)`, restricted to `ball p r`; `g (0,0) = 0`
  because `p ∈ frontier Ω` and `Ω` is open.
-/

namespace ClosureElasticity.DomainBridges

open Set

local notation "X" => OAI.Elasticity.X

/-- Two mutually inverse maps, smooth on open sets, give a frozen chart. -/
theorem exists_chart {f g : X → X} {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g t)
    (hst : ∀ x ∈ s, f x ∈ t) (hts : ∀ y ∈ t, g y ∈ s)
    (hl : ∀ x ∈ s, g (f x) = x) (hr : ∀ y ∈ t, f (g y) = y) :
    ∃ e : OpenPartialHomeomorph X X, e.source = s ∧ e.target = t ∧ (∀ x, e x = f x) ∧
      (∀ y, e.symm y = g y) :=
  ⟨{ toFun := f
     invFun := g
     source := s
     target := t
     map_source' := hst
     map_target' := hts
     left_inv' := hl
     right_inv' := hr
     continuousOn_toFun := hf.continuousOn
     continuousOn_invFun := hg.continuousOn
     open_source := hs
     open_target := ht }, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The frozen `SmoothBoundary` from charts given as pairs of maps. -/
theorem smoothBoundary_of {Ω : Set X}
    (h : ∀ x ∈ frontier Ω, ∃ (f g : X → X) (s t : Set X), IsOpen s ∧ IsOpen t ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f s ∧ ContDiffOn ℝ (⊤ : ℕ∞) g t ∧
      (∀ x ∈ s, f x ∈ t) ∧ (∀ y ∈ t, g y ∈ s) ∧
      (∀ x ∈ s, g (f x) = x) ∧ (∀ y ∈ t, f (g y) = y) ∧
      x ∈ s ∧ f x 0 = 0 ∧ ∀ y ∈ s, y ∈ Ω ↔ 0 < f y 0) :
    OAI.Elasticity.SmoothBoundary Ω := by
  intro x hx
  obtain ⟨f, g, s, t, hs, ht, hf, hg, hst, hts, hl, hr, hxs, hx0, hΩ⟩ := h x hx
  obtain ⟨e, hes, het, hef, heg⟩ := exists_chart hs ht hf hg hst hts hl hr
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hes]; exact hxs
  · have : (e : X → X) = f := funext hef
    rw [this, hes]; exact hf
  · have : (e.symm : X → X) = g := funext heg
    rw [this, het]; exact hg
  · rw [hef]; exact hx0
  · intro y hy
    rw [hes] at hy
    rw [hef]; exact hΩ y hy

/-! ## Reader B -/

theorem bridgeB_domain_aux : ClosureElasticity.BridgeB_domain := by
  intro Ω ⟨hΩo, hΩb, hΩc, hΩs⟩
  refine ⟨hΩo.preimage eB.continuous, ?_, ?_, ?_⟩
  · exact (eB.toHomeomorph.isConnected_preimage).2 hΩc
  · first
    | exact eB.antilipschitzWith.isBounded_preimage hΩb
    | exact eB.antilipschitz.isBounded_preimage hΩb
    | (rw [← eB.image_symm_eq_preimage]
       exact (eB.symm : ReaderB.X →L[ℝ] X).lipschitz.isBounded_image hΩb)
  apply smoothBoundary_of
  intro x hx
  have hx' : eB x ∈ frontier Ω := by
    have h := (eB.toHomeomorph.preimage_frontier Ω).symm ▸ hx
    exact h
  obtain ⟨U, V, hU, hV, hxU, φ, ψ, hφ, hψ, hφU, hψφ, hφΩ, hφF⟩ := hΩs (eB x) hx'
  -- `ψ` maps `V` into `U` and inverts `φ` there.
  have hψV : ∀ v ∈ V, ψ v ∈ U ∧ φ (ψ v) = v := by
    intro v hv
    rw [← hφU] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hψφ hu]; exact ⟨hu, rfl⟩
  have hφV : ∀ u ∈ U, φ u ∈ V := fun u hu => hφU ▸ mem_image_of_mem φ hu
  refine ⟨fun y => eB.symm (-(φ (eB y))), fun z => eB.symm (ψ (-(eB z))),
    eB ⁻¹' U, (fun z => -(eB z)) ⁻¹' V, hU.preimage eB.continuous,
    hV.preimage eB.continuous.neg, ?_, ?_, ?_, ?_, ?_, ?_, hxU, ?_, ?_⟩
  · exact eB.symm.contDiff.comp_contDiffOn
      ((hφ.comp eB.contDiff.contDiffOn (fun y hy => hy)).neg)
  · exact eB.symm.contDiff.comp_contDiffOn
      (hψ.comp eB.contDiff.neg.contDiffOn (fun z hz => hz))
  · intro y hy
    simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply, neg_neg]
    exact hφV _ hy
  · intro z hz
    simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact (hψV _ hz).1
  · intro y hy
    simp only [ContinuousLinearEquiv.apply_symm_apply, neg_neg]
    rw [hψφ hy, ContinuousLinearEquiv.symm_apply_apply]
  · intro z hz
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [(hψV _ hz).2, neg_neg, ContinuousLinearEquiv.symm_apply_apply]
  · have h0 : φ (eB x) ∈ V ∩ {y | y 0 = 0} := hφF ▸ mem_image_of_mem φ ⟨hx', hxU⟩
    have h1 : (eB.symm (-(φ (eB x)))) 0 = -(φ (eB x) 0) := by simp
    rw [h1, h0.2, neg_zero]
  · intro y hy
    have h1 : (eB.symm (-(φ (eB y)))) 0 = -(φ (eB y) 0) := by simp
    rw [h1, neg_pos]
    constructor
    · intro hyΩ
      have h := hφΩ ▸ mem_image_of_mem φ (show eB y ∈ Ω ∩ U from ⟨hyΩ, hy⟩)
      exact h.2
    · intro hneg
      have h : φ (eB y) ∈ φ '' (Ω ∩ U) := hφΩ ▸ ⟨hφV _ hy, hneg⟩
      obtain ⟨u, ⟨huΩ, huU⟩, hu⟩ := h
      have : u = eB y := by rw [← hψφ huU, hu, hψφ hy]
      show eB y ∈ Ω
      rw [← this]; exact huΩ

/-! ## Reader A -/

/-- The vector `(a, b, c)` of the frozen `ℝ³`. -/
noncomputable def vec3 (a b c : ℝ) : X := eB.symm ![a, b, c]

@[simp] theorem vec3_0 (a b c : ℝ) : vec3 a b c 0 = a := by simp [vec3]
@[simp] theorem vec3_1 (a b c : ℝ) : vec3 a b c 1 = b := by simp [vec3]
@[simp] theorem vec3_2 (a b c : ℝ) : vec3 a b c 2 = c := by simp [vec3]

theorem vec3_eta (z : X) : vec3 (z 0) (z 1) (z 2) = z := by
  ext i; fin_cases i <;> simp

theorem contDiff_vec3 {a b c : X → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => vec3 (a y) (b y) (c y) := by
  refine contDiff_piLp' _ (fun i => ?_)
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

theorem contDiff_comp_pair {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {a b : X → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => g (a y, b y) := by
  first
  | exact hg.comp (ha.prodMk hb)
  | exact hg.comp (ha.prod hb)

theorem bridgeA_domain_aux : ClosureElasticity.BridgeA_domain := by
  intro Ω ⟨hΩo, hΩc, hΩb, hΩs⟩
  refine ⟨hΩo, hΩc, hΩb, ?_⟩
  apply smoothBoundary_of
  intro p hp
  obtain ⟨r, R, g, hr, hg, hΩ⟩ := hΩs p hp
  -- rigid coordinates
  let w : X → X := fun y => R (y - p)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := R.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun y => w y i := (contDiff_piLp _).1 hw
  let F : X → ℝ := fun y => g (w y 0, w y 1) - w y 2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_comp_pair hg (hwi 0) (hwi 1)).sub (hwi 2)
  let f : X → X := fun y => vec3 (F y) (w y 0) (w y 1)
  let k : X → X := fun z => p + R.symm (vec3 (z 1) (z 2) (g (z 1, z 2) - z 0))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_vec3 hF (hwi 0) (hwi 1)
  have hzi : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun z : X => z i :=
    fun i => (contDiff_piLp _).1 contDiff_id i
  have hk : ContDiff ℝ (⊤ : ℕ∞) k :=
    contDiff_const.add (R.symm.contDiff.comp
      (contDiff_vec3 (hzi 1) (hzi 2) ((contDiff_comp_pair hg (hzi 1) (hzi 2)).sub (hzi 0))))
  have hkf : ∀ y, k (f y) = y := by
    intro y
    simp only [k, f, F, vec3_0, vec3_1, vec3_2, sub_sub_cancel, vec3_eta, w,
      LinearIsometryEquiv.symm_apply_apply]
    abel
  have hfk : ∀ z, f (k z) = z := by
    intro z
    simp only [k, f, F, w, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply,
      vec3_0, vec3_1, vec3_2, sub_sub_cancel]
    exact vec3_eta z
  have hΩF : ∀ y ∈ Metric.ball p r, y ∈ Ω ↔ 0 < F y := by
    intro y hy
    rw [hΩ y hy, sub_pos]
  -- `F p = 0`
  have hFp : F p = 0 := by
    have hpb : p ∈ Metric.ball p r := Metric.mem_ball_self hr
    rw [hΩo.frontier_eq] at hp
    have hle : F p ≤ 0 := le_of_not_gt (fun h => hp.2 ((hΩF p hpb).2 h))
    refine le_antisymm hle (le_of_not_gt (fun hlt => ?_))
    have ho : IsOpen (Metric.ball p r ∩ F ⁻¹' Iio 0) :=
      Metric.isOpen_ball.inter (isOpen_Iio.preimage hF.continuous)
    obtain ⟨y, ⟨hyb, hyF⟩, hyΩ⟩ :=
      (mem_closure_iff.1 hp.1) _ ho ⟨hpb, show F p < 0 from hlt⟩
    exact absurd ((hΩF y hyb).1 hyΩ) (not_lt.2 (le_of_lt hyF))
  refine ⟨f, k, Metric.ball p r, k ⁻¹' Metric.ball p r, Metric.isOpen_ball,
    Metric.isOpen_ball.preimage hk.continuous, hf.contDiffOn, hk.contDiffOn,
    fun y hy => by simp only [mem_preimage, hkf]; exact hy, fun z hz => hz,
    fun y _ => hkf y, fun z _ => hfk z, Metric.mem_ball_self hr, ?_, ?_⟩
  · simpa [f] using hFp
  · intro y hy
    rw [hΩF y hy]
    simp [f]

end ClosureElasticity.DomainBridges

theorem bridgeA_domain : ClosureElasticity.BridgeA_domain :=
  ClosureElasticity.DomainBridges.bridgeA_domain_aux

theorem bridgeB_domain : ClosureElasticity.BridgeB_domain :=
  ClosureElasticity.DomainBridges.bridgeB_domain_aux

/-! ## The readings modulo the analytic bridges -/

theorem closure_A_thm_main_of_DN (hB : ClosureElasticity.BridgeA_DN) :
    type_of% @ReaderA.reading_thm_main :=
  ClosureElasticity.closure_A_thm_main bridgeA_domain hB

theorem closure_A_abstract_of_DN (hB : ClosureElasticity.BridgeA_DN) :
    type_of% @ReaderA.reading_abstract :=
  ClosureElasticity.closure_A_abstract bridgeA_domain hB

theorem closure_B_main_of_DN (hB : ClosureElasticity.BridgeB_DN) :
    type_of% @ReaderB.readingMain :=
  ClosureElasticity.closure_B_main bridgeB_domain hB

theorem closure_B_abstract_of_DN (hB : ClosureElasticity.BridgeB_DN) :
    type_of% @ReaderB.readingAbstract :=
  ClosureElasticity.closure_B_abstract bridgeB_domain hB

#print axioms bridgeA_domain
#print axioms bridgeB_domain
#print axioms closure_A_thm_main_of_DN
#print axioms closure_A_abstract_of_DN
#print axioms closure_B_main_of_DN
#print axioms closure_B_abstract_of_DN
