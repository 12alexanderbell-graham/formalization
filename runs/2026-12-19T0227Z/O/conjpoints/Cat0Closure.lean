import Closure.CPCat0Axis
import Closure.ConjPointsB

/-!
# O143 reader B's CAT(0) corollary from OpenAI's library (run 2026-12-19T0227Z)

Reader B's `reading_no_cat0_action`: OpenAI's manifold has no proper cocompact isometric action of
`π₁(M, x₀)` (any base point) on a nonempty proper CAT(0) space.

* `no_proper_cocompact`: a group with commuting elements `f, h` of infinite order in OpenAI's shear
  configuration (`h = [a,b]`, `hf = [c,d]`, `a,b` commuting with `f`, `c,d` with `h`) has no proper
  cocompact isometric action on a nonempty proper CAT(0) space. Minimal displacement is attained
  (OpenAI's `NoNPC.displacement_attains_minimum`), an element of infinite order has no fixed point
  (a fixed point would put all its powers in a finite set), then `CPCat0.shear_obstruction_cat0`.
* `closure_B_reading_no_cat0_action`: reader B's reading, for OpenAI's `GluedConstruction.Manifold`
  (the manifold of the frozen `main_theorem`'s proof, with its metric without conjugate points and
  no metric of nonpositive curvature, through yesterday's bridges), given `FiberInfiniteOrder`:
  OpenAI's two fiber classes have infinite order in `π₁`. The relations are OpenAI's
  `actual_loop_relations`; the base point is moved along a path.
-/

open Set

set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

namespace CPCat0

open OAI.ThreeManifold

variable {G : Type*} [Group G] {X : Type*} [MetricSpace X]

/-- The action of `G` on `X` through `ρ`. -/
def actOf (ρ : G →* (X ≃ᵢ X)) : MulAction G X where
  smul g x := ρ g x
  one_smul x := by simp [HSMul.hSMul]
  mul_smul g k x := by simp [HSMul.hSMul, map_mul]

/-- In a proper action, an element of infinite order fixes no point. -/
theorem no_fixed_of_infinite (ρ : G →* (X ≃ᵢ X))
    (hP : ∀ K : Set X, IsCompact K → {γ : G | ((ρ γ) '' K ∩ K).Nonempty}.Finite)
    {g : G} (hg : ¬ IsOfFinOrder g) (x : X) : ρ g x ≠ x := by
  intro hx
  have hfin := hP {x} isCompact_singleton
  have hinj : Function.Injective (fun n : ℕ => g ^ n) := injective_pow_iff_not_isOfFinOrder.2 hg
  apply Set.infinite_range_of_injective hinj
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨x, ⟨x, rfl, ?_⟩, rfl⟩
  simp only [map_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, hx, ih]

/-- No proper cocompact isometric action on a nonempty proper CAT(0) space, for a group with
OpenAI's shear configuration of infinite-order elements. -/
theorem no_proper_cocompact [ProperSpace X] [Nonempty X] (hX : ReaderB.Conj.IsCAT0 X)
    (ρ : G →* (X ≃ᵢ X)) (hρ : ReaderB.Conj.ProperCocompact G X ρ) (f h a b c d : G)
    (hf : ¬ IsOfFinOrder f) (hh : ¬ IsOfFinOrder h) (hfh : Commute f h) (hfa : Commute f a)
    (hfb : Commute f b) (hhc : Commute h c) (hhd : Commute h d) (hrel : h = a * b * a⁻¹ * b⁻¹)
    (hrel2 : h * f = c * d * c⁻¹ * d⁻¹) : False := by
  obtain ⟨hP, K, hK, hcov⟩ := hρ
  letI : MulAction G X := actOf ρ
  have hsmul : ∀ (g : G) (x : X), g • x = ρ g x := fun _ _ => rfl
  haveI : IsIsometricSMul G X := ⟨fun g => by
    have : (fun x : X => g • x) = ρ g := funext fun x => hsmul g x
    rw [this]; exact (ρ g).isometry⟩
  haveI : ProperlyDiscontinuousSMul G X := ⟨fun {K₁ K₂} hK₁ hK₂ => by
    refine (hP (K₁ ∪ K₂) (hK₁.union hK₂)).subset ?_
    rintro γ ⟨y, ⟨z, hz, rfl⟩, hy⟩
    exact ⟨γ • z, ⟨z, Or.inl hz, (hsmul γ z).symm⟩, Or.inr hy⟩⟩
  have hcov' : ∀ x : X, ∃ k : G, k • x ∈ K := by
    intro x
    have : x ∈ ⋃ γ : G, (ρ γ) '' K := by rw [hcov]; trivial
    obtain ⟨γ, z, hz, rfl⟩ := Set.mem_iUnion.1 this
    refine ⟨γ⁻¹, ?_⟩
    rw [hsmul, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact hz
  have hmin : ∀ g : G, (OAI.ThreeManifold.NonpositiveMetric.CNMidpoint.minset ⇑(ρ g)).Nonempty := by
    intro g
    obtain ⟨x, hx⟩ := NoNPC.displacement_attains_minimum g hK hcov'
    exact ⟨x, fun y => by simpa only [hsmul] using hx y⟩
  refine shear_obstruction_cat0 hX (ρ f) (ρ h) (ρ a) (ρ b) (ρ c) (ρ d) (hmin f) (hmin h)
    (no_fixed_of_infinite ρ hP hf) (no_fixed_of_infinite ρ hP hh) (hfh.map ρ) (hfa.map ρ)
    (hfb.map ρ) (hhc.map ρ) (hhd.map ρ) ?_ ?_
  · rw [hrel]; simp [map_mul, map_inv]
  · rw [← map_mul, hrel2]; simp [map_mul, map_inv]

/-- The one input not yet proved here: OpenAI's two fiber classes have infinite order in `π₁`
(OpenAI's library proves only `fiberClass_ne_one`). -/
def FiberInfiniteOrder : Prop := ∀ i : Bool, ¬ IsOfFinOrder (GluedConstruction.fiberClass i)

/-- Transport of a proper cocompact action along a group isomorphism. -/
theorem properCocompact_comp {G' : Type*} [Group G'] (e : G' ≃* G) (ρ : G →* (X ≃ᵢ X))
    (hρ : ReaderB.Conj.ProperCocompact G X ρ) :
    ReaderB.Conj.ProperCocompact G' X (ρ.comp e.toMonoidHom) := by
  obtain ⟨hP, K, hK, hcov⟩ := hρ
  refine ⟨fun L hL => ?_, K, hK, ?_⟩
  · have := (hP L hL).preimage (f := e) e.injective.injOn
    exact this.subset fun γ hγ => hγ
  · rw [← hcov]; ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨γ, hγ⟩; exact ⟨e γ, hγ⟩
    · rintro ⟨γ, hγ⟩; exact ⟨e.symm γ, by simpa using hγ⟩

/-- Reader B's CAT(0) corollary, for OpenAI's manifold, given `FiberInfiniteOrder`. -/
theorem closure_B_reading_no_cat0_action (hinf : FiberInfiniteOrder) :
    type_of% @ReaderB.Conj.reading_no_cat0_action := by
  obtain ⟨δ, hδ, hhalf, hn⟩ := CompactMetric.exists_uniform_compact_noConjugatePoints
  have hd : δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hδ, hhalf⟩
  let M := ↑GluedConstruction.Manifold
  letI : ChartedSpace E3 M := GluedConstruction.realCharts
  haveI : IsManifold I3 ((⊤ : ℕ∞) : WithTop ℕ∞) M := GluedConstruction.realSmooth
  letI := CPBridge.euclCharts M
  haveI := CPBridge.euclCharts_isManifold (M := M)
  haveI : PathConnectedSpace M := by
    haveI := ChartedSpace.locallyPathConnectedSpace ReaderB.Conj.E3 M
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨M, inferInstance, CPBridge.euclCharts M, CPBridge.euclCharts_isManifold,
    inferInstance, inferInstance, inferInstance, inferInstance,
    CPBridge.orient_B GluedConstruction.manifold_oriented,
    CPBridge.bridgeB_noConj M (CompactMetric.realCompactMetric hd) (hn δ hd le_rfl),
    fun hh => CompactMetric.realCompact_noNPC _ (CPBridge.bridgeB_nonpos M hh).choose_spec, ?_⟩
  intro x₀ X _ _ _ hX ρ hρ
  let e : FundamentalGroup M GluedConstruction.basePoint ≃* FundamentalGroup M x₀ :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _)
  obtain ⟨a, b, c, d, hfh, hfa, hfb, hhc, hhd, hrel, hrel2⟩ :=
    GluedConstruction.actual_loop_relations
  exact no_proper_cocompact hX (ρ.comp e.toMonoidHom) (properCocompact_comp e ρ hρ)
    (GluedConstruction.fiberClass false) (GluedConstruction.fiberClass true) a b c d
    (hinf false) (hinf true) hfh hfa hfb hhc hhd hrel hrel2

end CPCat0

#print axioms CPCat0.no_proper_cocompact
#print axioms CPCat0.closure_B_reading_no_cat0_action
