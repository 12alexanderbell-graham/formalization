import Closure.FFBSDGalRealize

/-!
# `Gal(Ω/K) ≃ Gal(L/K)` for any separable closure `L` embedded in an algebraic closure `Ω`, continuously

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, piece P3b of `runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`. General tool,
Mathlib plus run 0027Z's `fixes_of_sep`, any characteristic.

* `continuous_of_spec`: a group hom `f : Gal(Ω/K) →* Gal(L/K)` with `ι (f σ l) = σ (ι l)` for a `K`-embedding
  `ι : L → Ω` is continuous for the Krull topologies (only fields; no separability or normality);
* `res ι` for `[IsSepClosure K L]`, `Ω` algebraically closed and algebraic over `K`, `ι : L →ₐ[K] Ω`: the restriction
  of `σ` to `ι(L) = separableClosure K Ω`, pulled back to `L`; `res_spec : ι (res ι σ l) = σ (ι l)`;
* **`resEquiv ι : Gal(Ω/K) ≃* Gal(L/K)`**, `resEquiv_continuous`. Injectivity is `fixes_of_sep`: an automorphism of
  `Ω` fixing the separable closure is the identity (`Ω/K^sep` is purely inseparable).
-/

open IntermediateField

noncomputable section

namespace FFBSDGalRes

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

/-- **Continuity criterion** for maps between Galois groups compatible with an embedding. -/
theorem continuous_of_spec (f : Gal(Ω/K) →* Gal(L/K)) (ι : L →ₐ[K] Ω)
    (hf : ∀ σ l, ι (f σ l) = σ (ι l)) : Continuous f := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K L U).mp hU
  let E' : IntermediateField K Ω := E.map ι
  haveI : FiniteDimensional K E' := LinearEquiv.finiteDimensional (E.equivMap ι).toLinearEquiv
  have hopen := E'.fixingSubgroup_isOpen
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hopen.mem_nhds E'.fixingSubgroup.one_mem) ?_
  intro σ hσ
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro l hl
  apply ι.toRingHom.injective
  change ι (f σ l) = ι l
  rw [hf]
  exact hσ (ι l) ⟨l, hl, rfl⟩

variable [IsSepClosure K L] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (ι : L →ₐ[K] Ω)

lemma mem_sep (l : L) : ι l ∈ separableClosure K Ω :=
  mem_separableClosure_iff.mpr ((Algebra.IsSeparable.isSeparable K l).map ι ι.toRingHom.injective)

/-- `ι` into the separable closure of `K` in `Ω`. -/
def ιS : L →ₐ[K] separableClosure K Ω := ι.codRestrict (separableClosure K Ω).toSubalgebra (mem_sep ι)

lemma ιS_surjective : Function.Surjective (ιS ι) := by
  letI : Algebra L (separableClosure K Ω) := (ιS ι).toRingHom.toAlgebra
  haveI : IsScalarTower K L (separableClosure K Ω) :=
    IsScalarTower.of_algebraMap_eq fun c => ((ιS ι).commutes c).symm
  haveI : IsSepClosed L := IsSepClosure.sep_closed K
  haveI : Algebra.IsSeparable L (separableClosure K Ω) :=
    Algebra.isSeparable_tower_top_of_isSeparable K L _
  exact IsSepClosed.algebraMap_surjective L (separableClosure K Ω)

/-- `L ≃ₐ[K] separableClosure K Ω` along `ι`. -/
def eS : L ≃ₐ[K] separableClosure K Ω :=
  AlgEquiv.ofBijective (ιS ι) ⟨(ιS ι).toRingHom.injective, ιS_surjective ι⟩

lemma eS_coe (l : L) : ((eS ι l : separableClosure K Ω) : Ω) = ι l := rfl

lemma eS_symm_coe (s : separableClosure K Ω) : ι ((eS ι).symm s) = s := by
  rw [← eS_coe, AlgEquiv.apply_symm_apply]

/-- Restriction to `ι(L)`, pulled back to `L`. -/
def res : Gal(Ω/K) →* Gal(L/K) :=
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Ω := IsAlgClosure.normal K Ω
  (AlgEquiv.autCongr (eS ι).symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom (separableClosure K Ω))

theorem res_spec (σ : Gal(Ω/K)) (l : L) : ι (res ι σ l) = σ (ι l) := by
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Ω := IsAlgClosure.normal K Ω
  change ι ((eS ι).symm ((AlgEquiv.restrictNormalHom (separableClosure K Ω) σ) (eS ι l))) = σ (ι l)
  rw [eS_symm_coe, ← eS_coe ι l]
  exact AlgEquiv.restrictNormal_commutes σ (separableClosure K Ω) (eS ι l)

theorem res_continuous : Continuous (res ι) := continuous_of_spec (res ι) ι (res_spec ι)

theorem res_injective : Function.Injective (res ι) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hfix : σ ∈ (⊤ ⊓ separableClosure K Ω).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨l, hl⟩ := ιS_surjective ι ⟨y, hy.2⟩
    have hy' : ι l = y := congrArg Subtype.val hl
    rw [← hy', ← res_spec, hσ]
    rfl
  have h := FFBSDGal.fixes_of_sep ⊤ σ hfix
  rw [fixingSubgroup_top] at h
  exact (Subgroup.mem_bot).mp h

theorem res_surjective : Function.Surjective (res ι) := by
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Ω := IsAlgClosure.normal K Ω
  intro τ
  obtain ⟨ρ, hρ⟩ := (AlgEquiv.autCongr (eS ι).symm).surjective τ
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := separableClosure K Ω) Ω ρ
  refine ⟨σ, ?_⟩
  change (AlgEquiv.autCongr (eS ι).symm) (AlgEquiv.restrictNormalHom (separableClosure K Ω) σ) = τ
  rw [hσ, hρ]

/-- **`Gal(Ω/K) ≃* Gal(L/K)`** for a separable closure `L` with a `K`-embedding into `Ω`. -/
def resEquiv : Gal(Ω/K) ≃* Gal(L/K) := MulEquiv.ofBijective (res ι) ⟨res_injective ι, res_surjective ι⟩

theorem resEquiv_spec (σ : Gal(Ω/K)) (l : L) : ι (resEquiv ι σ l) = σ (ι l) := res_spec ι σ l

theorem resEquiv_continuous : Continuous (resEquiv ι) := res_continuous ι

end FFBSDGalRes
