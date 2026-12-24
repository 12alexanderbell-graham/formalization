import Closure.FFCurveSepFinite
import Closure.FFCurveNormFin

/-!
# The normalization of a normal integral scheme in a finite separable extension of its function field is finite
(general tool, Mathlib only, any characteristic)

Run 2026-12-24T1227Z, piece (ii-b) of the curve-model route (`../CURVE_ROUTE.md`). For an integral scheme `Y`, a field
`K` and `φ : K(Y) → K`, `genMap φ : Spec K ⟶ Y` goes through the generic point. Then:

* `preimage_eq_top`: the preimage of every nonempty open is everything;
* `secIso`, **`app_secIso`**: `Γ(Spec K, genMap⁻¹ U) ≅ K`, and `Γ(Y, U) → Γ(Spec K, genMap⁻¹ U) → K` is the germ at
  the generic point followed by `φ`;
* `finite_ic`: the integral closure of `Γ(Y, U)` in `Γ(Spec K, genMap⁻¹ U)` is finite for every affine `U` when
  nonempty affine sections are noetherian and integrally closed and `K / K(Y)` is finite separable (`finite_of_sep`
  through `secIso`; the empty case by `finite_integralClosure_of_subsingleton`);
* **`isFinite_genMap`**: `(genMap φ).fromNormalization` is a finite morphism (`isFinite_fromNormalization`);
* `affine_ic`: on an integral scheme with integrally closed stalks every nonempty affine `Γ` is integrally closed;
  **`isFinite_genMap_of_stalks`**: the same for `Y` locally noetherian with integrally closed stalks.

OpenAI's `Scheme.Hom.finite_fromNormalization` proves finiteness only under `[CharZero k]`; with `Y = ℙ¹_k` and a
separating transcendental `t` of a global function field `K`, this is the characteristic-`p` case the curve model of
readers A and C needs.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory

variable {Y : Scheme} [IsIntegral Y] {K : Type} [Field K] (φ : Y.functionField ⟶ CommRingCat.of K)

/-- `Spec K → Y` through the generic point, along `φ : K(Y) → K`. -/
noncomputable abbrev genMap : Spec (CommRingCat.of K) ⟶ Y :=
  Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y)

theorem gen_mem (U : Y.Opens) (hU : (U : Set Y).Nonempty) : genericPoint Y ∈ U :=
  ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

theorem preimage_eq_top (U : Y.Opens) (hU : (U : Set Y).Nonempty) : genMap φ ⁻¹ᵁ U = ⊤ := by
  refine top_unique fun z _ => ?_
  show Y.fromSpecStalk (genericPoint Y) (Spec.map φ z) ∈ U
  have e : Spec.map φ z = IsLocalRing.closedPoint Y.functionField :=
    have h1 : (Spec.map φ z).asIdeal.IsPrime := PrimeSpectrum.isPrime _
    have h2 : (IsLocalRing.closedPoint Y.functionField).asIdeal.IsPrime := PrimeSpectrum.isPrime _
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
  rw [e, Scheme.fromSpecStalk_closedPoint]
  exact gen_mem U hU

/-- The sections of `Spec K` over the preimage of a nonempty open, identified with `K`. -/
noncomputable def secIso (U : Y.Opens) (hU : (U : Set Y).Nonempty) :
    Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U) ≅ CommRingCat.of K :=
  (Spec (CommRingCat.of K)).presheaf.mapIso (eqToIso (preimage_eq_top φ U hU).symm).op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
theorem app_secIso (U : Y.Opens) (hU : (U : Set Y).Nonempty) :
    (genMap φ).app U ≫ (secIso φ U hU).hom =
      Y.presheaf.germ U (genericPoint Y) (gen_mem U hU) ≫ φ := by
  rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app (gen_mem U hU)]
  simp only [secIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, Category.assoc]
  rw [Scheme.Hom.naturality_assoc, ← Functor.map_comp_assoc]
  erw [show ∀ i : Opposite.op (⊤ : (Spec (CommRingCat.of K)).Opens) ⟶ Opposite.op ⊤,
      (Spec (CommRingCat.of K)).presheaf.map i = 𝟙 _ from
    fun i => by rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]]
  erw [Category.id_comp, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

end FFCurveFin

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory

variable {Y : Scheme} [IsIntegral Y] {K : Type} [Field K] (φ : Y.functionField ⟶ CommRingCat.of K)

theorem finite_ic (U : Y.Opens) (hU : IsAffineOpen U)
    (hA : (U : Set Y).Nonempty → IsNoetherianRing Γ(Y, U) ∧ IsIntegrallyClosed Γ(Y, U)) [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [FiniteDimensional Y.functionField K] [Algebra.IsSeparable Y.functionField K] :
    letI := ((genMap φ).app U).hom.toAlgebra
    Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U)) := by
  letI := ((genMap φ).app U).hom.toAlgebra
  rcases (U : Set Y).eq_empty_or_nonempty with he | hne
  · have : Subsingleton Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U) :=
      ⟨fun a b => TopCat.Presheaf.section_ext (Spec (CommRingCat.of K)).sheaf _ a b
        (fun x hx => absurd (show genMap φ x ∈ (U : Set Y) from hx) (by rw [he]; exact id))⟩
    exact finite_integralClosure_of_subsingleton
  · have : Nonempty U := hne.to_subtype
    obtain ⟨_, _⟩ := hA hne
    have hfr := functionField_isFractionRing_of_isAffineOpen Y U hU
    letI : Algebra Γ(Y, U) K := ((algebraMap Y.functionField K).comp (algebraMap Γ(Y, U) Y.functionField)).toAlgebra
    have : IsScalarTower Γ(Y, U) Y.functionField K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral Γ(Y, U) (integralClosure Γ(Y, U) Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U)) :=
      inferInstance
    let e := secIso φ U hne
    let g : integralClosure Γ(Y, U) Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U) →ₐ[Γ(Y, U)] K :=
      { toRingHom := e.hom.hom.comp (integralClosure Γ(Y, U) _).val.toRingHom
        commutes' := fun a => by
          have h := congrArg (fun m => m.hom a) (app_secIso φ U hne)
          simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
          change e.hom.hom (((genMap φ).app U).hom a) = algebraMap Y.functionField K (algebraMap Γ(Y, U) Y.functionField a)
          rw [hφ]
          exact h }
    refine finite_of_sep (F := Y.functionField) g ?_
    intro a b hab
    apply Subtype.ext
    exact (ConcreteCategory.bijective_of_isIso e.hom).1 hab

/-- **The normalization of an integral scheme `Y` in a finite separable extension `K` of its function field is finite
over `Y`**, when every nonempty affine open of `Y` has noetherian, integrally closed sections (`Y` normal and locally
noetherian). Any characteristic: this is what OpenAI's `finite_fromNormalization` gives only under `[CharZero k]`. -/
theorem isFinite_genMap [QuasiCompact (genMap φ)] [QuasiSeparated (genMap φ)]
    (hY : ∀ U : Y.Opens, IsAffineOpen U → (U : Set Y).Nonempty →
      IsNoetherianRing Γ(Y, U) ∧ IsIntegrallyClosed Γ(Y, U))
    [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [FiniteDimensional Y.functionField K] [Algebra.IsSeparable Y.functionField K] :
    IsFinite (genMap φ).fromNormalization :=
  isFinite_fromNormalization _ fun U hU => finite_ic φ U hU (hY U hU) hφ


/-- **Sections of a scheme with integrally closed stalks are integrally closed** on every nonempty affine open of an
integral scheme. -/
theorem affine_ic {Y : Scheme} [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(Y, U) := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ _ => ?_
  let y : PrimeSpectrum Γ(Y, U) := ⟨p, inferInstance⟩
  have hy : hU.fromSpec y ∈ U := by
    have h := Set.mem_range_self (f := ⇑hU.fromSpec) y
    rw [hU.range_fromSpec] at h
    exact h
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hU.fromSpec y, hy⟩
  have h2 : IsLocalization p.primeCompl (Y.presheaf.stalk (hU.fromSpec y)) := hU.isLocalization_stalk' y hy
  have hs := hY (hU.fromSpec y)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Y.presheaf.stalk (hU.fromSpec y))).toRingEquiv.symm

/-- **`isFinite_genMap` for a normal, locally noetherian integral scheme** (stalks integrally closed). -/
theorem isFinite_genMap_of_stalks [IsLocallyNoetherian Y] [QuasiCompact (genMap φ)] [QuasiSeparated (genMap φ)]
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [FiniteDimensional Y.functionField K] [Algebra.IsSeparable Y.functionField K] :
    IsFinite (genMap φ).fromNormalization :=
  isFinite_genMap φ (fun U hU hne =>
    have : Nonempty U := hne.to_subtype
    ⟨IsLocallyNoetherian.component_noetherian ⟨U, hU⟩, affine_ic hY U hU⟩) hφ

end FFCurveFin
