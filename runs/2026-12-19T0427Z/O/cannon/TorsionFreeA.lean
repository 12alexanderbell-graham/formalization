import Closure.CannonA2

/-!
# O130: reader A's torsion-free corollary closed outright (run 2026-12-19T0427Z)

`ReaderA.reading_cor_torsion_free`: for a torsion-free hyperbolic `G` with sphere boundary, an
isometric, proper, cocompact, FREE action on `H³` whose quotient `X` is compact, covered by `H³`
with the orbits as fibres, and has `π₁(X, x) ≅ G` at every point.

* The action: OpenAI's frozen `cannon` (through `bridgeA_boundary`), pushed to reader A's
  permutations as in `closure_A_reading_main`; freeness from torsion-freeness and properness
  (`frozen_free_of_torsionFree`, copied from the 2026-12-03 closure).
* The quotient: `quotient_package`, general for any free proper cocompact action by homeomorphisms
  on the upper half-space, from Mathlib at the pin: `IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul`
  (covering map), `IsQuotientCoveringMap.fundamentalGroupEquiv` (`π₁(X) ≃* Gᵐᵒᵖ` for a simply
  connected cover; `H³` is convex, hence contractible), compactness as the image of the compact
  fundamental set.

This corollary was filed on 2026-12-03 as "needs covering-space theory: Mathlib has `IsCoveringMap` but
not the deck-group/π₁ identification"; Mathlib at OpenAI's pin has it (`Mathlib/Topology/Homotopy/Lifting.lean`).
-/

namespace CannonA2

open OAI.CannonRelease

/-- The only consequence of the frozen theorem toward the torsion-free corollaries: freeness. -/
theorem frozen_free_of_torsionFree {G : Type*} [Group G] (ρ : G →* H3Isom)
    (hρ : ProperAction ρ) (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∀ g : G, ∀ x : HyperbolicThree, (ρ g).val x = x → g = 1 := by
  intro g x hx
  apply htf
  have hfin := hρ {x} isCompact_singleton
  have hpow : ∀ n : ℕ, (ρ (g ^ n)).val x = x := by
    intro n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih =>
      rw [pow_succ, map_mul]
      show (ρ (g ^ n)).val ((ρ g).val x) = x
      rw [hx, ih]
  by_contra hno
  have hinj : Function.Injective (fun n : ℕ => g ^ n) := injective_pow_iff_not_isOfFinOrder.mpr hno
  have : Set.Infinite (Set.range (fun n : ℕ => g ^ n)) := Set.infinite_range_of_injective hinj
  apply this
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨x, rfl, by rw [hpow n]; exact rfl⟩

/-- The properties of the pushed action `homA.comp ρ` (the proof of `conclA`, kept per conjunct). -/
theorem conclA_spec {G : Type*} [Group G] (ρ : G →* H3Isom) (hpr : ProperAction ρ)
    (hco : CocompactAction ρ) :
    ReaderA.IsIsometric (homA.comp ρ) ∧ ReaderA.IsProperAction (homA.comp ρ) ∧
      ReaderA.IsCocompactAction (homA.comp ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g p q
    exact frozen_isom_preserves_hArg (ρ g) p q
  · intro K hK
    refine (hpr K hK).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩
  · obtain ⟨K, hK, hcov⟩ := hco
    refine ⟨K, hK, Set.eq_univ_of_forall fun x => ?_⟩
    obtain ⟨g, y, hy, hgy⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨g, y, hy, hgy⟩

/-- A free, proper, cocompact action on reader A's `H³` by homeomorphisms: the quotient is compact,
`H³ → H³/G` is a covering map with the orbits as fibres, and `π₁(H³/G, x) ≅ G` at every point. -/
theorem quotient_package {G : Type} [Group G] (ρ : G →* Equiv.Perm ReaderA.H3)
    (hcont : ∀ g, Continuous (ρ g)) (hpr : ReaderA.IsProperAction ρ)
    (hco : ReaderA.IsCocompactAction ρ) (hfree : ∀ g p, ρ g p = p → g = 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : ReaderA.H3 → X),
      Continuous π ∧ Function.Surjective π ∧ IsCoveringMap π ∧ CompactSpace X ∧
      (∀ p q, π p = π q ↔ ∃ g, ρ g p = q) ∧
      ∀ x : X, Nonempty (FundamentalGroup X x ≃* G) := by
  letI : MulAction G ReaderA.H3 := MulAction.compHom _ ρ
  have hsmul : ∀ (g : G) (p : ReaderA.H3), g • p = ρ g p := fun _ _ => rfl
  have : ContinuousConstSMul G ReaderA.H3 := ⟨fun g => hcont g⟩
  have : ProperlyDiscontinuousSMul G ReaderA.H3 := ⟨fun {K L} hK hL => by
    refine (hpr (K ∪ L) (hK.union hL)).subset ?_
    intro g hg
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hg
    exact ⟨g • x, ⟨x, Or.inl hx, rfl⟩, Or.inr hy⟩⟩
  have hopen : IsOpen {p : Fin 3 → ℝ | 0 < p 2} := isOpen_lt continuous_const (continuous_apply 2)
  have : LocallyCompactSpace ReaderA.H3 := hopen.locallyCompactSpace
  have : T2Space ReaderA.H3 := inferInstanceAs (T2Space {p : Fin 3 → ℝ // 0 < p 2})
  have : IsCancelSMul G ReaderA.H3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g x h => hfree g x h)
  have hconv : Convex ℝ {p : Fin 3 → ℝ | 0 < p 2} :=
    convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).isLinear 0
  have : ContractibleSpace ReaderA.H3 :=
    hconv.contractibleSpace ⟨![0, 0, 1], by simp⟩
  have : SimplyConnectedSpace ReaderA.H3 := SimplyConnectedSpace.ofContractible _
  let X := Quotient (MulAction.orbitRel G ReaderA.H3)
  let π : ReaderA.H3 → X := Quotient.mk _
  have hq : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  have hfG : ∀ {e₁ e₂ : ReaderA.H3}, π e₁ = π e₂ ↔ e₁ ∈ MulAction.orbit G e₂ := by
    intro e₁ e₂
    exact Quotient.eq
  have hp : IsQuotientCoveringMap π G := hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul hfG
  refine ⟨X, inferInstance, π, hq.continuous, hq.surjective, hp.isCoveringMap, ?_, ?_, ?_⟩
  · obtain ⟨K, hK, hcov⟩ := hco
    have himg : π '' K = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨p, rfl⟩ := hq.surjective x
      have hp' : p ∈ ⋃ g, (ρ g) '' K := by rw [hcov]; trivial
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hp'
      obtain ⟨q, hq', hgq⟩ := hg
      exact ⟨q, hq', (hfG.mpr ⟨g, hgq⟩).symm⟩
    exact ⟨by rw [← himg]; exact hK.image hq.continuous⟩
  · intro p q
    refine hfG.trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hsmul, ← hg]
      exact inv_smul_smul g q
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      show g⁻¹ • q = p
      rw [← hg, hsmul]
      exact inv_smul_smul g p
  · intro x
    obtain ⟨e, he⟩ := hq.surjective x
    exact ⟨(hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.inv' G).symm⟩

/-- Reader A's `cor:torsion-free`, closed outright from the frozen `OAI.CannonRelease.cannon`. -/
theorem closure_A_reading_cor_torsion_free : type_of% @ReaderA.reading_cor_torsion_free := by
  intro G _ S hS htf hbd
  obtain ⟨hfin, hconn, δ, hthin⟩ := hS
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  have hTS : SimpleGraph.mulCayley ((symmGens hfin.toFinset : Finset G) : Set G) =
      ReaderA.cayleyGraph S := by
    rw [mulCayley_symmGens, Set.Finite.coe_toFinset, readerA_cayley_eq]
  have hc : (SimpleGraph.mulCayley ((symmGens hfin.toFinset : Finset G) : Set G)).Connected := by
    rw [hTS]; exact hconn
  have hD : (mkCD hfin.toFinset hc).graph = ReaderA.cayleyGraph S := hTS
  obtain ⟨e⟩ := bridgeA_boundary G S (mkCD hfin.toFinset hc) hD ⟨hfin, hconn, δ, hthin⟩
  obtain ⟨h⟩ := hbd
  obtain ⟨ρ, hpr, hco, -⟩ := OAI.CannonRelease.cannon G (mkCD hfin.toFinset hc)
    (readerA_thin_to_frozen S _ hD δ hthin) ⟨e.symm.trans h⟩
  have hfree := frozen_free_of_torsionFree ρ hpr htf
  obtain ⟨hiso, hpr', hco'⟩ := conclA_spec ρ hpr hco
  exact ⟨homA.comp ρ, hiso, hpr', hco', fun g p hgp => hfree g p hgp,
    quotient_package (homA.comp ρ) (fun g => (ρ g).val.continuous) hpr' hco'
      (fun g p hgp => hfree g p hgp)⟩

end CannonA2

#print axioms CannonA2.closure_A_reading_cor_torsion_free
