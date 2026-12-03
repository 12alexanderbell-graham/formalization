import Readings.elasticity
import ComparatorChallenges.ElasticityUniqueness

/-!
# Closure of the elasticity family (challenge `ElasticityUniqueness`, scope document 372)

Frozen theorem: `OAI.Elasticity.global_uniqueness : MainClaim`. Every reader models `H¹`, traces and
the displacement-to-traction (DN) map differently from the frozen model (frozen: `H1` = closure of
jets of `C^∞(ℝ³)` fields in `L²(Ω) × L²(Ω)³`, `BoundaryData` = `H1` modulo the closure of test jets,
`DN f g = energy (dirichletSolution f) g.out` with `dirichletSolution` a `Classical.choose` that
falls back to `f.out`). The readers' DN equalities are relational ("for all weak solutions"), so
each main reading needs the direction reader-DN-equality → frozen `DN … = DN …`.

## Links (reader theorem → frozen theorem / gap / missing bridge)

Reader A
* `reading_thm_main` → `global_uniqueness`, closed modulo two named bridges
  (`closure_A_thm_main`): `BridgeA_domain` (graph boundary ⇒ frozen `SmoothBoundary`: build the
  chart `x ↦ (g(y₀,y₁) - y₂, y₀, y₁)`, `y = R (x - p)`, restricted to the ball; `g(0,0) = 0` from
  `p ∈ frontier Ω`) and `BridgeA_DN` (needs: (i) `DirichletSolvable` below, (ii) every frozen `H1`
  element is an `IsH1` pair (integration by parts for smooth jets, then the `L²` limit), (iii) a
  frozen `WeakSolution` with trace `f` is an `IsSolFor` for the representative `f.out`, i.e.
  frozen zero-trace = reader `IsH10` (both are the `H¹`-closure of test fields; the frozen closure
  is in the product `L²` topology, A's in the `ℝ≥0∞` squared distance)). The admissibility bridge
  is proved (`admissibleA_frozen`, A's coefficients are `C^∞` on `ℝ³`).
* `reading_abstract` (equality on `Ω̄`) → `closure_A_abstract`: from the main reading and
  continuity, modulo the same bridges.
* `reading_exists_unique_solution`, `reading_pairing_indep_extension`: no frozen statement (the
  frozen `DN` presupposes well-posedness inside a `Classical.choose`); undisclosed against the scope
  document (which states only the uniqueness of the moduli). Open (c): existence is Lax–Milgram +
  Korn's second inequality (absent from Mathlib); independence is the density of `C_c^∞(Ω)` in
  `H¹₀` plus `L²`-continuity of the energy form. Both are true as stated.

Reader B (space `Fin 3 → ℝ`, transported by `eB = EuclideanSpace.equiv`)
* `readingMain` → `global_uniqueness`, closed modulo `BridgeB_domain` (flattening charts with an
  inverse on the image ⇒ frozen `OpenPartialHomeomorph` charts with orientation `0 < e y 0`; B's
  half-space is `y 0 < 0`, so compose with `y ↦ -y`) and `BridgeB_DN` (same analytic content as
  `BridgeA_DN`). Proved here: B's coefficients only agree on `Ω̄` with smooth `g`, so the frozen
  theorem is applied to the extensions (`admissibleB_frozen`), and `DNEqual` is invariant under
  changing the coefficients off `Ω` (`Bform_congr`, `DNEqual_congr`).
* `readingAbstract` → `closure_B_abstract`: a common `L` with `IsDNOperator` for both pairs gives
  `DNEqual`, then the main reading; modulo the same bridges.
* `readingExistsUnique`: no frozen statement; undisclosed; open (c) as for A.

Reader C
* `reading_main`, `reading_abstract`: gap (b). `HasWeakGrad` tests the weak derivative against
  every `φ ∈ C_c^∞(ℝ³)` (no `tsupport φ ⊆ Ω`), which forces zero boundary values: C's `H1` is
  `H¹₀`, not `H¹`. Proved: `gap_C_const_not_mem_H1` (the constant field `e₀` is not in C's `H1` on
  any nonempty bounded open `Ω`) while `frozen_const_jet_mem` (its jet is in the frozen `SmoothJets`).
  Consequence (argued, not formalized: needs the trace theorem and Dirichlet uniqueness on `H¹₀`):
  C's `TraceSpace` is `{f | f = 0 H²-a.e. on ∂Ω}`, every weak solution in C's sense is `0`, so
  `DNRel λ μ f g r ↔ r = 0` for every admissible pair, C's hypothesis `hΛ` holds for all pairs,
  and both readings are false (constant pairs `(1,1)` and `(2,1)` on the unit ball). Hence no
  bridge from C's hypothesis to the frozen `DN` equality can exist.
* `reading_unique_solution`: no frozen statement; undisclosed; true in C's degenerate model
  (the only solution is `0`) for the same unformalized reasons.

## Audit of the frozen statement
* `SmoothBoundary`: smooth charts with smooth inverse, `Ω ∩ source = {0 < e y 0}`; the boundary is
  then `{e y 0 = 0}` in each chart. Matches a `C^∞` domain. `Admissible`: `C^∞` on an open
  neighbourhood of `Ω̄`, positivity on `Ω̄`, as printed. Conclusion on `Ω` as printed.
* `dirichletSolution`'s junk branch (`f.out`) is excluded exactly by the named fact
  `DirichletSolvable` (Lax–Milgram + Korn in the frozen model; not proved here);
  `dirichletSolution_spec` shows that under it the chosen element is a weak solution with trace `f`.
  If the junk branch were taken, `DN` would pair `f.out` (not a solution) and the hypothesis
  `DN₁ = DN₂` would not be the printed one; with `DirichletSolvable` it is.
* Independence of `DN f g` from the representative `g.out`: for a frozen `WeakSolution u`,
  `energy u v = energy u w` whenever `SameTrace v w`, because `v - w` has zero trace and `energy`
  is linear in its second slot once its integrand is integrable (`λ, μ` continuous on the compact
  `Ω̄`, jets in `L²`, so the Bochner integral is genuine). Not formalized (time): it needs that the
  closures of `SmoothJets` and `TestJets` are additive subgroups (so `SameTrace` is an equivalence
  and `Quot.mk` equality gives `SameTrace`) and the integrability of the energy integrand.
-/

namespace ClosureElasticity

open MeasureTheory Set

/-! ## Helpers -/

theorem smooth_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Differentiable ℝ g := by
  first
  | exact hg.differentiable (by simp)
  | exact hg.differentiable le_top
  | exact hg.differentiable (by decide)

theorem smooth_continuous_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Continuous (fderiv ℝ g) := by
  first
  | exact hg.continuous_fderiv (by simp)
  | exact hg.continuous_fderiv le_top
  | exact hg.continuous_fderiv (by decide)

/-! ## Reader A -/

/-- Reader A's coefficients (`C^∞` on all of `ℝ³`) are admissible in the frozen sense. -/
theorem admissibleA_frozen {Ω : Set ReaderA.E3} {lam mu : ReaderA.E3 → ℝ}
    (h : ReaderA.Admissible Ω lam mu) : OAI.Elasticity.Admissible Ω lam mu :=
  ⟨⟨univ, isOpen_univ, subset_univ _, h.1.contDiffOn⟩,
    ⟨univ, isOpen_univ, subset_univ _, h.2.1.contDiffOn⟩, h.2.2⟩

/-- Missing bridge (geometry): reader A's graph boundary gives the frozen chart boundary. -/
def BridgeA_domain : Prop :=
  ∀ Ω : Set ReaderA.E3, ReaderA.IsSmoothDomain Ω → OAI.Elasticity.Domain Ω

/-- Missing bridge (analysis): reader A's relational DN equality gives the frozen `DN` equality. -/
def BridgeA_DN : Prop :=
  ∀ (Ω : Set ReaderA.E3) (lam₁ mu₁ lam₂ mu₂ : ReaderA.E3 → ℝ), OAI.Elasticity.Domain Ω →
    OAI.Elasticity.Admissible Ω lam₁ mu₁ → OAI.Elasticity.Admissible Ω lam₂ mu₂ →
    ReaderA.DNMapEq Ω lam₁ mu₁ lam₂ mu₂ →
    OAI.Elasticity.DN Ω lam₁ mu₁ = OAI.Elasticity.DN Ω lam₂ mu₂

theorem closure_A_thm_main (hD : BridgeA_domain) (hB : BridgeA_DN) :
    type_of% @ReaderA.reading_thm_main := by
  intro Ω hΩ lam₁ mu₁ lam₂ mu₂ h₁ h₂ hΛ x hx
  have hd := hD Ω hΩ
  have key := OAI.Elasticity.global_uniqueness Ω hd lam₁ mu₁ lam₂ mu₂
    (admissibleA_frozen h₁) (admissibleA_frozen h₂)
    (hB Ω lam₁ mu₁ lam₂ mu₂ hd (admissibleA_frozen h₁) (admissibleA_frozen h₂) hΛ)
  exact ⟨key.1 x hx, key.2 x hx⟩

/-- The abstract's equality on `Ω̄` follows from the equality on `Ω` by continuity. -/
theorem closure_A_abstract (hD : BridgeA_domain) (hB : BridgeA_DN) :
    type_of% @ReaderA.reading_abstract := by
  intro Ω hΩ lam₁ mu₁ lam₂ mu₂ h₁ h₂ hΛ
  have hm := closure_A_thm_main hD hB Ω hΩ lam₁ mu₁ lam₂ mu₂ h₁ h₂ hΛ
  refine ⟨?_, ?_⟩
  · exact Set.EqOn.of_subset_closure (fun x hx => (hm x hx).1) h₁.1.continuous.continuousOn
      h₂.1.continuous.continuousOn subset_closure subset_rfl
  · exact Set.EqOn.of_subset_closure (fun x hx => (hm x hx).2) h₁.2.1.continuous.continuousOn
      h₂.2.1.continuous.continuousOn subset_closure subset_rfl

/-! ## Reader B (space `Fin 3 → ℝ`, transported by `EuclideanSpace.equiv`) -/

/-- The identification of the frozen `ℝ³` with reader B's `Fin 3 → ℝ`. -/
noncomputable abbrev eB : OAI.Elasticity.X ≃L[ℝ] ReaderB.X := EuclideanSpace.equiv (Fin 3) ℝ

theorem closure_preimage_eB_subset (Ω : Set ReaderB.X) :
    closure (eB ⁻¹' Ω) ⊆ eB ⁻¹' closure Ω :=
  closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage eB.continuous)

/-- Reader B's coefficients, replaced by their global smooth extensions, are admissible in the
frozen sense on the transported domain. -/
theorem admissibleB_frozen {Ω : Set ReaderB.X} {l m g k : ReaderB.X → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hge : ∀ x ∈ closure Ω, g x = l x) (hke : ∀ x ∈ closure Ω, k x = m x)
    (hpos : ∀ x ∈ closure Ω, 0 < m x ∧ 0 < 3 * l x + 2 * m x) :
    OAI.Elasticity.Admissible (eB ⁻¹' Ω) (g ∘ eB) (k ∘ eB) := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (hg.comp eB.contDiff).contDiffOn⟩,
    ⟨univ, isOpen_univ, subset_univ _, (hk.comp eB.contDiff).contDiffOn⟩, ?_⟩
  intro x hx
  have hx' : eB x ∈ closure Ω := closure_preimage_eB_subset Ω hx
  simp only [Function.comp_apply]
  rw [hge _ hx', hke _ hx']
  exact hpos _ hx'

/-- `Bform` only sees the coefficients on `Ω`. -/
theorem Bform_congr {Ω : Set ReaderB.X} (hΩ : MeasurableSet Ω) {l m l' m' : ReaderB.X → ℝ}
    (hl : EqOn l l' Ω) (hm : EqOn m m' Ω) :
    ReaderB.Bform Ω l m = ReaderB.Bform Ω l' m' := by
  funext a b
  unfold ReaderB.Bform
  refine setIntegral_congr_fun hΩ (fun x hx => ?_)
  simp only [hl hx, hm hx]

theorem DNEqual_congr {Ω : Set ReaderB.X} (hΩ : MeasurableSet Ω)
    {l₁ m₁ l₂ m₂ l₁' m₁' l₂' m₂' : ReaderB.X → ℝ}
    (hl₁ : EqOn l₁ l₁' Ω) (hm₁ : EqOn m₁ m₁' Ω) (hl₂ : EqOn l₂ l₂' Ω) (hm₂ : EqOn m₂ m₂' Ω) :
    ReaderB.DNEqual Ω l₁ m₁ l₂ m₂ ↔ ReaderB.DNEqual Ω l₁' m₁' l₂' m₂' := by
  unfold ReaderB.DNEqual ReaderB.IsWeakSol
  rw [Bform_congr hΩ hl₁ hm₁, Bform_congr hΩ hl₂ hm₂]

/-- Missing bridge (geometry): reader B's flattening-chart domain, transported to the frozen space,
is a frozen `Domain`. -/
def BridgeB_domain : Prop :=
  ∀ Ω : Set ReaderB.X, ReaderB.GoodDomain Ω → OAI.Elasticity.Domain (eB ⁻¹' Ω)

/-- Missing bridge (analysis): reader B's relational DN equality gives the frozen `DN` equality
of the transported coefficients. -/
def BridgeB_DN : Prop :=
  ∀ (Ω : Set ReaderB.X) (lam₁ mu₁ lam₂ mu₂ : ReaderB.X → ℝ), ReaderB.GoodDomain Ω →
    OAI.Elasticity.Domain (eB ⁻¹' Ω) →
    OAI.Elasticity.Admissible (eB ⁻¹' Ω) (lam₁ ∘ eB) (mu₁ ∘ eB) →
    OAI.Elasticity.Admissible (eB ⁻¹' Ω) (lam₂ ∘ eB) (mu₂ ∘ eB) →
    ReaderB.DNEqual Ω lam₁ mu₁ lam₂ mu₂ →
    OAI.Elasticity.DN (eB ⁻¹' Ω) (lam₁ ∘ eB) (mu₁ ∘ eB) =
      OAI.Elasticity.DN (eB ⁻¹' Ω) (lam₂ ∘ eB) (mu₂ ∘ eB)

theorem closure_B_main (hD : BridgeB_domain) (hB : BridgeB_DN) :
    type_of% @ReaderB.readingMain := by
  intro Ω hΩ l₁ m₁ l₂ m₂ h₁ h₂ hDN
  obtain ⟨g₁, hg₁, hg₁e⟩ := h₁.1
  obtain ⟨k₁, hk₁, hk₁e⟩ := h₁.2.1
  obtain ⟨g₂, hg₂, hg₂e⟩ := h₂.1
  obtain ⟨k₂, hk₂, hk₂e⟩ := h₂.2.1
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  have e₁ : EqOn l₁ g₁ Ω := fun x hx => (hg₁e x (subset_closure hx)).symm
  have e₂ : EqOn m₁ k₁ Ω := fun x hx => (hk₁e x (subset_closure hx)).symm
  have e₃ : EqOn l₂ g₂ Ω := fun x hx => (hg₂e x (subset_closure hx)).symm
  have e₄ : EqOn m₂ k₂ Ω := fun x hx => (hk₂e x (subset_closure hx)).symm
  have hDN' : ReaderB.DNEqual Ω g₁ k₁ g₂ k₂ := (DNEqual_congr hΩm e₁ e₂ e₃ e₄).mp hDN
  have a₁ := admissibleB_frozen hg₁ hk₁ hg₁e hk₁e h₁.2.2
  have a₂ := admissibleB_frozen hg₂ hk₂ hg₂e hk₂e h₂.2.2
  have hd := hD Ω hΩ
  have key := OAI.Elasticity.global_uniqueness (eB ⁻¹' Ω) hd _ _ _ _ a₁ a₂
    (hB Ω g₁ k₁ g₂ k₂ hΩ hd a₁ a₂ hDN')
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : eB.symm y ∈ eB ⁻¹' Ω := by
      simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hy
    have := key.1 _ hy'
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [e₁ hy, e₃ hy, this]
  · have hy' : eB.symm y ∈ eB ⁻¹' Ω := by
      simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hy
    have := key.2 _ hy'
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [e₂ hy, e₄ hy, this]

/-- A common pairing `L` for both pairs gives reader B's `DNEqual`, hence the abstract follows from
the main theorem. -/
theorem closure_B_abstract (hD : BridgeB_domain) (hB : BridgeB_DN) :
    type_of% @ReaderB.readingAbstract := by
  intro Ω hΩ l₁ m₁ l₂ m₂ h₁ h₂ L hL₁ hL₂
  exact closure_B_main hD hB Ω hΩ l₁ m₁ l₂ m₂ h₁ h₂
    (fun w g u₁ u₂ hu₁ hu₂ => by rw [← hL₁ w g u₁ hu₁, ← hL₂ w g u₂ hu₂])

/-! ## Reader C: the weak gradient is tested against all of `C_c^∞(ℝ³)` (gap) -/

/-- The constant field `e₀` (first component `1`, the others `0`): a rigid translation. -/
def constC : ReaderC.VecField := fun k _ => if k = 0 then 1 else 0

/-- `∫ ∂_i g = 0` for a smooth compactly supported `g` on `ℝ³`. -/
theorem integral_partialD_eq_zero {g : ReaderC.E3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (i : Fin 3) :
    ∫ x, ReaderC.partialD i g x = 0 := by
  have hd := smooth_differentiable hg
  have hcf : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single i 1) :=
    (smooth_continuous_fderiv hg).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ g x (EuclideanSpace.single i 1) :=
    hgc.fderiv_apply (𝕜 := ℝ) _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ReaderC.E3 => (1 : ℝ)) (g := g) (v := EuclideanSpace.single i 1)
    (by simp) (by simpa using hcf.integrable_of_hasCompactSupport hcs)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [ReaderC.partialD] using h

/-- **Gap (C).** Reader C's `H1 Ω` contains no constant field `e₀`, on any nonempty bounded open
`Ω`: testing the weak-derivative identity against `C_c^∞(ℝ³)` (not `C_c^∞(Ω)`) forces zero
boundary values. -/
theorem gap_C_const_not_mem_H1 {Ω : Set ReaderC.E3} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : constC ∉ ReaderC.H1 Ω := by
  rintro ⟨G, _, hL2G, hw⟩
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hc0 : ∀ x, constC 0 x = 1 := fun x => by simp [constC]
  -- Step 1: `G 0 0 = 0` a.e. on `Ω` (test functions supported in `Ω`).
  have hint : IntegrableOn (G 0 0) Ω volume := (hL2G 0 0).integrable one_le_two
  have hzero : ∀ᵐ x ∂volume, x ∈ Ω → G 0 0 x = 0 := by
    refine hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrableOn ?_
    intro g hg hgc hgs
    have h1 := hw 0 0 g hg hgc
    have hout : ∀ x, x ∉ Ω → g x = 0 := fun x hx =>
      Function.notMem_support.mp (fun h => hx (hgs (subset_tsupport _ h)))
    have hdout : ∀ x, x ∉ Ω → ReaderC.partialD 0 g x = 0 := by
      intro x hx
      have : fderiv ℝ g x = 0 :=
        Function.notMem_support.mp (fun h => hx (hgs (support_fderiv_subset ℝ h)))
      simp [ReaderC.partialD, this]
    have hL : ∫ x in Ω, constC 0 x * ReaderC.partialD 0 g x = 0 := by
      simp only [hc0, one_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdout]
      exact integral_partialD_eq_zero hg hgc 0
    have hR : ∫ x in Ω, G 0 0 x * g x = 0 := by linarith
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (fun x hx => by simp [hout x hx])]
    simpa [smul_eq_mul, mul_comm] using hR
  -- Step 2: test against `x₀ · b(x)` with a bump `b = 1` near `Ω̄`.
  obtain ⟨R, hR0, hRΩ⟩ := hΩb.subset_ball_lt 0 0
  let b : ContDiffBump (0 : ReaderC.E3) := ⟨R, R + 1, hR0, by linarith⟩
  let φ : ReaderC.E3 → ℝ := fun x => (EuclideanSpace.proj (0 : Fin 3) : ReaderC.E3 →L[ℝ] ℝ) x * b x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (EuclideanSpace.proj (0 : Fin 3) : ReaderC.E3 →L[ℝ] ℝ).contDiff.mul b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hpd : ∀ x ∈ Ω, ReaderC.partialD 0 φ x = 1 := by
    intro x hx
    have hev : φ =ᶠ[nhds x] ⇑(EuclideanSpace.proj (0 : Fin 3) : ReaderC.E3 →L[ℝ] ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hRΩ hx)) (fun y hy => by
        simp [φ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)])
    rw [ReaderC.partialD, hev.fderiv_eq, ContinuousLinearMap.fderiv]
    simp
  have h2 := hw 0 0 φ hφ hφc
  have hL : ∫ x in Ω, constC 0 x * ReaderC.partialD 0 φ x = ∫ x in Ω, (1 : ℝ) :=
    setIntegral_congr_fun hΩm (fun x hx => by simp [hc0, hpd x hx])
  have hR : ∫ x in Ω, G 0 0 x * φ x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(ae_restrict_iff' hΩm).mpr hzero] with x hx
    simp [hx]
  rw [hL, hR, neg_zero] at h2
  have hpos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hne).ne' hΩb.measure_lt_top.ne
  simp [Measure.real] at h2
  linarith

/-- The frozen `H1` (and the paper's `H¹(Ω)`) contains the jet of every constant field. -/
theorem frozen_const_jet_mem {Ω : Set OAI.Elasticity.X} (hΩb : Bornology.IsBounded Ω)
    (c : OAI.Elasticity.V) :
    ∃ j ∈ OAI.Elasticity.SmoothJets Ω, j.1 =ᵐ[volume.restrict Ω] fun _ => c := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hf : MemLp (fun _ : OAI.Elasticity.X => c) 2 (volume.restrict Ω) := memLp_const c
  have h0 : ∀ i, OAI.Elasticity.coordDeriv (fun _ : OAI.Elasticity.X => c) i = fun _ => 0 := by
    intro i; funext x; simp [OAI.Elasticity.coordDeriv]
  have hd : ∀ i, MemLp (OAI.Elasticity.coordDeriv (fun _ : OAI.Elasticity.X => c) i) 2
      (volume.restrict Ω) := fun i => by rw [h0 i]; exact memLp_const _
  exact ⟨(hf.toLp _, fun i => (hd i).toLp _), ⟨_, hf, hd, contDiff_const, rfl, rfl⟩,
    hf.coeFn_toLp⟩

/-! ## Frozen statement: the `Classical.choose` branch of `dirichletSolution` -/

/-- Named missing fact (Lax–Milgram + Korn in the frozen model): the junk branch of
`dirichletSolution` is never taken for admissible coefficients. -/
def DirichletSolvable : Prop :=
  ∀ Ω : Set OAI.Elasticity.X, OAI.Elasticity.Domain Ω → ∀ lam mu : OAI.Elasticity.X → ℝ,
    OAI.Elasticity.Admissible Ω lam mu → ∀ f : OAI.Elasticity.BoundaryData Ω,
      ∃ u, OAI.Elasticity.trace Ω u = f ∧ OAI.Elasticity.WeakSolution Ω lam mu u

theorem dirichletSolution_spec {Ω : Set OAI.Elasticity.X} {lam mu : OAI.Elasticity.X → ℝ}
    {f : OAI.Elasticity.BoundaryData Ω}
    (h : ∃ u, OAI.Elasticity.trace Ω u = f ∧ OAI.Elasticity.WeakSolution Ω lam mu u) :
    OAI.Elasticity.trace Ω (OAI.Elasticity.dirichletSolution Ω lam mu f) = f ∧
      OAI.Elasticity.WeakSolution Ω lam mu (OAI.Elasticity.dirichletSolution Ω lam mu f) := by
  unfold OAI.Elasticity.dirichletSolution
  rw [dif_pos h]
  exact Classical.choose_spec h

end ClosureElasticity

#print axioms ClosureElasticity.closure_A_thm_main
#print axioms ClosureElasticity.closure_A_abstract
#print axioms ClosureElasticity.closure_B_main
#print axioms ClosureElasticity.closure_B_abstract
#print axioms ClosureElasticity.gap_C_const_not_mem_H1
#print axioms ClosureElasticity.frozen_const_jet_mem
#print axioms ClosureElasticity.dirichletSolution_spec
