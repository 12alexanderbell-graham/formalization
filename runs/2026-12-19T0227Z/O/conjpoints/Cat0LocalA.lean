import Closure.CPCat0Local
import Closure.CPForwardA

/-!
# O143 reader A's strong obstruction, modulo the metric Cartan–Hadamard theorem (run 2026-12-19T0227Z)

Reader A's `reading_thm_main_strong_obstruction`: OpenAI's manifold, with its metric without conjugate
points and no metric of nonpositive curvature (reader A's coordinate formalism), has no proper
cocompact CAT(0) action of `π₁` (any base point) and no locally CAT(0) length metric inducing its
topology.

* `cat0_of_cat0On`: reader A's CAT(0) (`IsCAT0On dist univ`: segments and the comparison inequality
  for every segment and every `t ∈ [0, 1]`) gives reader B's (every midpoint is the segment's
  midpoint, by the inequality at `t = 1/2`).
* `no_cat0_action_A`: reader A's action conjunct, outright, from `no_proper_cocompact` and
  `fiberInfiniteOrder` (an action by isometries is a homomorphism to `X ≃ᵢ X`).
* `MetricCartanHadamardA` names the metric Cartan–Hadamard theorem in reader A's terms;
  `closure_A_reading_strong_obstruction` derives reader A's reading from it.
-/

open Set

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace CPCat0

open OAI.ThreeManifold

variable {X : Type} [MetricSpace X]

/-- Reader A's CAT(0) gives reader B's. -/
theorem cat0_of_cat0On (h : ReaderA.ConjPoints.IsCAT0On (dist : X → X → ℝ) Set.univ) :
    ReaderB.Conj.IsCAT0 X := by
  have hseg : ∀ a b : X, ∃ σ : ℝ → X, ReaderA.ConjPoints.IsGeodSeg dist σ a b := fun a b => by
    obtain ⟨σ, hσ, -⟩ := (h a trivial b trivial).1
    exact ⟨σ, hσ⟩
  refine ⟨fun a b => ?_, fun p a b m ha hb => ?_⟩
  · obtain ⟨σ, h0, h1, h2⟩ := hseg a b
    exact ⟨σ, h0, h1, h2⟩
  · obtain ⟨σ, hσ⟩ := hseg a b
    have hin : ∀ s ∈ Set.Icc 0 (dist a b), σ s ∈ (Set.univ : Set X) := fun _ _ => trivial
    have key := (h a trivial b trivial).2 σ hσ hin
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    -- `m` is the segment's midpoint
    have hm := key m trivial (1 / 2) hhalf
    rw [dist_comm m a, dist_comm m b, ha, hb] at hm
    have hm0 : dist m (σ (1 / 2 * dist a b)) ^ 2 ≤ 0 := by nlinarith [hm]
    have hmeq : m = σ (1 / 2 * dist a b) :=
      dist_eq_zero.1 (by nlinarith [dist_nonneg (x := m) (y := σ (1 / 2 * dist a b))])
    have hp := key p trivial (1 / 2) hhalf
    rw [← hmeq] at hp
    linarith

/-- The group homomorphism to `X ≃ᵢ X` of an isometric action. -/
noncomputable def isoHom (G : Type) [Group G] [MulAction G X] [IsIsometricSMul G X] :
    G →* (X ≃ᵢ X) where
  toFun g := IsometryEquiv.constSMul g
  map_one' := by ext x; simp
  map_mul' g k := by ext x; simp [mul_smul]

/-- No proper cocompact CAT(0) action in reader A's sense, for a group with the shear configuration
of infinite-order elements. -/
theorem no_hasAction_A (G : Type) [Group G] (f h a b c d : G)
    (hf : ¬ IsOfFinOrder f) (hh : ¬ IsOfFinOrder h) (hfh : Commute f h) (hfa : Commute f a)
    (hfb : Commute f b) (hhc : Commute h c) (hhd : Commute h d) (hrel : h = a * b * a⁻¹ * b⁻¹)
    (hrel2 : h * f = c * d * c⁻¹ * d⁻¹) : ¬ ReaderA.ConjPoints.HasProperCocompactCAT0Action G := by
  rintro ⟨X, _, _, _, _, hiso, hcat, hprop, K, hK, hcov⟩
  refine no_proper_cocompact (cat0_of_cat0On hcat) (isoHom G) ⟨fun L hL => ?_, K, hK, ?_⟩
    f h a b c d hf hh hfh hfa hfb hhc hhd hrel hrel2
  · refine (hprop L hL).subset ?_
    rintro γ ⟨y, ⟨k, hk, rfl⟩, hy⟩
    exact ⟨k, hk, hy⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    exact Set.mem_iUnion.2 ⟨g, k, hk, rfl⟩

/-- **Named classical input** (metric Cartan–Hadamard with the deck action of `π₁`), in reader A's
terms: a compact connected space with a locally CAT(0) length metric inducing its topology has, at
every base point, a proper cocompact CAT(0) action of its fundamental group. -/
def MetricCartanHadamardA : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] (d : M → M → ℝ),
    ReaderA.ConjPoints.IsMetricInducingTopology d → ReaderA.ConjPoints.IsLengthMetric d →
      ReaderA.ConjPoints.IsLocallyCAT0 d →
      ∀ x₀ : M, ReaderA.ConjPoints.HasProperCocompactCAT0Action (FundamentalGroup M x₀)

/-- Reader A's strong obstruction for OpenAI's manifold, given the metric Cartan–Hadamard theorem. -/
theorem closure_A_reading_strong_obstruction (hCH : MetricCartanHadamardA) :
    type_of% @ReaderA.ConjPoints.reading_thm_main_strong_obstruction := by
  obtain ⟨δ, hδ, hhalf, hn⟩ := CompactMetric.exists_uniform_compact_noConjugatePoints
  have hd : δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hδ, hhalf⟩
  let M := ↑GluedConstruction.Manifold
  letI : ChartedSpace E3 M := GluedConstruction.realCharts
  haveI : IsManifold I3 ((⊤ : ℕ∞) : WithTop ℕ∞) M := GluedConstruction.realSmooth
  letI := CPBridge.euclCharts M
  haveI := CPBridge.euclCharts_isManifold (M := M)
  obtain ⟨a, b, c, d, hfh, hfa, hfb, hhc, hhd, hrel, hrel2⟩ :=
    GluedConstruction.actual_loop_relations
  haveI : PathConnectedSpace M := by
    haveI := ChartedSpace.locallyPathConnectedSpace ReaderB.Conj.E3 M
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  have hact : ∀ x₀ : M, ¬ ReaderA.ConjPoints.HasProperCocompactCAT0Action (FundamentalGroup M x₀) := by
    intro x₀ hA
    let e : FundamentalGroup M GluedConstruction.basePoint ≃* FundamentalGroup M x₀ :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _)
    refine no_hasAction_A (FundamentalGroup M x₀) (e (GluedConstruction.fiberClass false))
      (e (GluedConstruction.fiberClass true)) (e a) (e b) (e c) (e d) ?_ ?_ (hfh.map e) (hfa.map e)
      (hfb.map e) (hhc.map e) (hhd.map e)
      (by rw [hrel, map_mul, map_mul, map_mul, map_inv, map_inv])
      (by rw [← map_mul, hrel2, map_mul, map_mul, map_mul, map_inv, map_inv]) hA
    · exact fun h => fiberInfiniteOrder false ((Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).1 h)
    · exact fun h => fiberInfiniteOrder true ((Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).1 h)
  refine ⟨M, inferInstance, CPBridge.euclCharts M,
    ⟨CPBridge.euclCharts_isManifold, inferInstance, inferInstance, inferInstance, inferInstance,
      CPBridge.orient_A GluedConstruction.manifold_oriented⟩,
    CPBridge.bridgeA_noConj M (CompactMetric.realCompactMetric hd) (hn δ hd le_rfl),
    fun hh => CompactMetric.realCompact_noNPC _ (CPBridge.bridgeA_nonpos M hh).choose_spec,
    hact, ?_⟩
  rintro ⟨dd, hdd, hL, hC⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact hact x₀ (hCH M dd hdd hL hC x₀)

end CPCat0

#print axioms CPCat0.cat0_of_cat0On
#print axioms CPCat0.closure_A_reading_strong_obstruction
