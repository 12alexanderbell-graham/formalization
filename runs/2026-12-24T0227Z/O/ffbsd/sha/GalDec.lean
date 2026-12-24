import Mathlib

/-!
# The decomposition map `Gal(Ω'/L) → Gal(Ω/k)` along an embedding `ι : Ω → Ω'`, continuous

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, sub-piece of P4 (`../ROUTE.md`). General tool, Mathlib only, any
characteristic: `k → L` fields, `Ω` an algebraic closure of `k`, `Ω'` algebraically closed over `L`,
`ι : Ω →ₐ[k] Ω'` (for O176: `L = K_v`, the completion; `δ` is the decomposition map of the place).

* `range_stable`: an `L`-automorphism `τ` of `Ω'` maps `ι(Ω)` onto itself (`ι(Ω)` is normal over `k`);
* **`dec ι : Gal(Ω'/L) →* Gal(Ω/k)`**, `dec_spec : ι (dec ι τ x) = τ (ι x)`;
* **`dec_continuous`** for the Krull topologies (a finite-dimensional `E ⊆ Ω` is fixed once the finitely many
  `ι(b i)` of a basis are, and `L(ι b)` is finite over `L`).
-/

open IntermediateField

noncomputable section

namespace FFBSDDec

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  (ι : Ω →ₐ[k] Ω')

/-- `ι(Ω)` as an intermediate field. -/
abbrev R : IntermediateField k Ω' := ι.fieldRange

/-- `Ω ≃ₐ[k] ι(Ω)`. -/
def eR : Ω ≃ₐ[k] R ι :=
  AlgEquiv.ofBijective (ι.codRestrict (R ι).toSubalgebra fun x => ⟨x, rfl⟩)
    ⟨fun a b h => ι.toRingHom.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

lemma eR_coe (x : Ω) : ((eR ι x : R ι) : Ω') = ι x := rfl

instance normalR : Normal k (R ι) := by
  haveI : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal k Ω := IsAlgClosure.normal k Ω
  exact Normal.of_algEquiv (eR ι)

/-- `τ` as a `k`-automorphism. -/
def toK : Gal(Ω'/L) →* Gal(Ω'/k) where
  toFun τ := τ.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **The decomposition map.** -/
def dec : Gal(Ω'/L) →* Gal(Ω/k) :=
  (AlgEquiv.autCongr (eR ι).symm).toMonoidHom.comp ((AlgEquiv.restrictNormalHom (R ι)).comp toK)

theorem dec_spec (τ : Gal(Ω'/L)) (x : Ω) : ι (dec ι τ x) = τ (ι x) := by
  change ι ((eR ι).symm ((AlgEquiv.restrictNormalHom (R ι) (toK τ)) (eR ι x))) = τ (ι x)
  rw [← eR_coe ι, AlgEquiv.apply_symm_apply]
  exact AlgEquiv.restrictNormal_commutes (toK τ) (R ι) (eR ι x)

/-- **The decomposition map is continuous.** -/
theorem dec_continuous : Continuous (dec (L := L) ι) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff k Ω U).mp hU
  let b := Module.finBasis k E
  let S : Set Ω' := Set.range fun i => ι (b i : Ω)
  haveI : Finite S := Set.finite_range _
  have hint : ∀ y ∈ S, IsIntegral L y := by
    rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := k) (b i : Ω)).map ι).tower_top
  haveI : FiniteDimensional L (adjoin L S) := finiteDimensional_adjoin hint
  have hopen := (adjoin L S).fixingSubgroup_isOpen
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hopen.mem_nhds (adjoin L S).fixingSubgroup.one_mem) ?_
  intro τ hτ
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
  have hb : ∀ i, dec ι τ (b i : Ω) = b i := fun i => by
    apply ι.toRingHom.injective
    change ι (dec ι τ (b i : Ω)) = ι (b i : Ω)
    rw [dec_spec]
    exact hτ _ (subset_adjoin L S ⟨i, rfl⟩)
  have hlin : ((dec ι τ : Ω ≃ₐ[k] Ω).toLinearEquiv.toLinearMap ∘ₗ E.val.toLinearMap) =
      E.val.toLinearMap := b.ext fun i => hb i
  intro x hx
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end FFBSDDec
