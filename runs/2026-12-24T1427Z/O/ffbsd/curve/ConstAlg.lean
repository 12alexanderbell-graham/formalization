import Mathlib

/-!
# A field algebraically closed in an extension: irreducible polynomials stay irreducible (general tool, Mathlib only)

Run 2026-12-24T1427Z, for step (iv) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`):
geometric connectedness of the model of a global function field `K` over its constant field `k` (reader A's
`hconst`: `k` algebraically closed in `K`).

* `integralClosure_eq_bot`: `hconst` says the integral closure of `k` in `K` is `k`;
* **`irreducible_map_of_const`**: a monic irreducible `f ∈ k[X]` stays irreducible in `K[X]` (Mathlib's
  `integralClosure.mem_lifts_of_monic_of_dvd_map`: a monic factor of `f` in `K[X]` has coefficients integral over `k`);
* **`minpoly_eq_map`**: for `α` algebraic over `k` in any `K`-algebra field `E`, `minpoly K α` is `minpoly k α`.
-/

namespace FFCurveFin

open Polynomial
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)

include hconst

theorem coeff_mem_of_const {g : K[X]} (hg : g ∈ lifts (algebraMap (integralClosure k K) K)) (n : ℕ) :
    g.coeff n ∈ Set.range (algebraMap k K) := by
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp hg n
  rw [← hc]
  exact hconst _ c.2.isAlgebraic

theorem irreducible_map_of_const {f : k[X]} (hf : Irreducible f) (hm : f.Monic) :
    Irreducible (f.map (algebraMap k K)) := by
  have hdeg : 0 < f.natDegree := Irreducible.natDegree_pos hf
  have hne0 : f.map (algebraMap k K) ≠ 0 := (hm.map _).ne_zero
  have hnu : ¬ IsUnit (f.map (algebraMap k K)) := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map] at this
    omega
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0
  set g' := g * C g.leadingCoeff⁻¹ with hg'
  have hg0 : g ≠ 0 := hg.ne_zero
  have hg'm : g'.Monic := monic_mul_leadingCoeff_inv hg0
  have hassoc : Associated g g' := associated_mul_unit_right g _
    (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)).isUnit)
  have hg'd : g' ∣ f.map (algebraMap k K) := hassoc.symm.dvd.trans hgd
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map K hm hg'm hg'd
  have hl' : g' ∈ lifts (algebraMap k K) := (lifts_iff_coeff_lifts _).mpr (coeff_mem_of_const hconst hl)
  obtain ⟨g0, hg0map, -, hg0m⟩ := lifts_and_degree_eq_and_monic hl' hg'm
  have hdvd : g0 ∣ f := by
    rw [← map_dvd_map' (algebraMap k K), hg0map]
    exact hg'd
  obtain ⟨c, hc⟩ := hdvd
  rcases hf.isUnit_or_isUnit hc with hu | hu
  · exfalso
    have : IsUnit g' := hg0map ▸ hu.map (mapRingHom (algebraMap k K))
    exact hg.not_isUnit (hassoc.isUnit_iff.mpr this)
  · have hpa : Associated g' (f.map (algebraMap k K)) := by
      refine ⟨(hu.map (mapRingHom (algebraMap k K))).unit, ?_⟩
      rw [IsUnit.unit_spec, ← hg0map, coe_mapRingHom, ← Polynomial.map_mul, ← hc]
    exact (hassoc.trans hpa).irreducible hg

theorem minpoly_eq_map {E : Type*} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] {α : E}
    (hα : IsIntegral k α) : minpoly K α = (minpoly k α).map (algebraMap k K) :=
  (minpoly.eq_of_irreducible_of_monic
    (irreducible_map_of_const hconst (minpoly.irreducible hα) (minpoly.monic hα))
    (by rw [aeval_map_algebraMap, minpoly.aeval]) ((minpoly.monic hα).map _)).symm

theorem adjoin_linearDisjoint {E : Type*} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] {α : E}
    (hα : IsIntegral k α) : (IntermediateField.adjoin k {α}).LinearDisjoint K := by
  let pb := IntermediateField.adjoin.powerBasis hα
  have hd : (minpoly k α).natDegree = (minpoly K α).natDegree := by
    rw [minpoly_eq_map hconst hα, natDegree_map]
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have e : ((IntermediateField.adjoin k {α}).val ∘ pb.basis) =
      (fun i : Fin (minpoly K α).natDegree => α ^ (i : ℕ)) ∘ finCongr hd := by
    ext i
    simp [pb, PowerBasis.coe_basis]
    rfl
  rw [e]
  exact (linearIndependent_pow α).comp _ (finCongr hd).injective

omit hconst in
theorem exists_prim [PerfectField k] {E : Type*} [Field E] [Algebra k E] (F' : IntermediateField k E)
    [FiniteDimensional k F'] : ∃ α : E, IntermediateField.adjoin k {α} = F' := by
  obtain ⟨α, h⟩ := Field.exists_primitive_element k F'
  refine ⟨α, ?_⟩
  simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
    congr_arg IntermediateField.lift h

/-- **An algebraic extension of `k` inside `E` is linearly disjoint from `K`** when `k` is perfect and algebraically
closed in `K`. -/
theorem algebraic_linearDisjoint [PerfectField k] {E : Type*} [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (B : IntermediateField k E) [Algebra.IsAlgebraic k B] : B.LinearDisjoint K := by
  let b := Module.Basis.ofVectorSpace k B
  refine IntermediateField.LinearDisjoint.of_basis_left b ?_
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let F' := IntermediateField.adjoin k ((fun i => (b i : E)) '' (s : Set _))
  have hint : ∀ x ∈ (fun i => (b i : E)) '' (s : Set _), IsIntegral k x := by
    rintro _ ⟨i, -, rfl⟩
    exact (IntermediateField.isIntegral_iff (S := B)).mp (Algebra.IsIntegral.isIntegral (b i))
  have : Finite ((fun i => (b i : E)) '' (s : Set _)) := (s.finite_toSet.image _).to_subtype
  have : FiniteDimensional k F' := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := exists_prim F'
  have hαi : IsIntegral k α := by
    have : α ∈ F' := hα ▸ IntermediateField.mem_adjoin_simple_self k α
    exact (IntermediateField.isIntegral_iff (S := F')).mp (Algebra.IsIntegral.isIntegral ⟨α, this⟩)
  have HF := adjoin_linearDisjoint hconst (K := K) hαi
  have hmem : ∀ i : s, (b i : E) ∈ IntermediateField.adjoin k {α} := fun i => by
    rw [hα]; exact IntermediateField.subset_adjoin _ _ ⟨i, i.2, rfl⟩
  let a : s → IntermediateField.adjoin k {α} := fun i => ⟨b i, hmem i⟩
  have ha : LinearIndependent k a := by
    have h1 : LinearIndependent k (fun i : s => b i) :=
      b.linearIndependent.comp (fun i : s => (i : Module.Basis.ofVectorSpaceIndex k B)) Subtype.val_injective
    have h2 : LinearIndependent k (fun i : s => (b i : E)) :=
      h1.map' B.val.toLinearMap (LinearMap.ker_eq_bot.mpr B.val.injective)
    exact LinearIndependent.of_comp (IntermediateField.adjoin k {α}).val.toLinearMap h2
  have H2 : LinearIndependent K ((IntermediateField.adjoin k {α}).val ∘ a) := HF.linearIndependent_left ha
  have e : (B.val ∘ b) ∘ (Subtype.val : s → _) = (IntermediateField.adjoin k {α}).val ∘ a := rfl
  rw [e]
  exact H2

/-- **`K ⊗[k] Ω` is a domain** for every algebraic extension `Ω` of a perfect `k` algebraically closed in `K`. -/
theorem isDomain_tensor [PerfectField k] (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω] :
    IsDomain (Ω ⊗[k] K) := by
  let E := AlgebraicClosure K
  let ι : Ω →ₐ[k] E := IsAlgClosed.lift
  let B := ι.fieldRange
  have : Algebra.IsAlgebraic k B :=
    (AlgEquiv.ofInjectiveField ι).isAlgebraic_iff.mp inferInstance
  have H := algebraic_linearDisjoint hconst (K := K) B
  have : IsDomain (ι.range ⊗[k] K) := H.isDomain
  exact (Algebra.TensorProduct.congr (AlgEquiv.ofInjectiveField ι) AlgEquiv.refl).toMulEquiv.isDomain

end FFCurveFin
