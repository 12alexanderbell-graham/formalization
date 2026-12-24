import Closure.FFCurveNormGen

/-!
# The function field of the normalization of an integral scheme in a finite extension `K` is `K`
(general tool, Mathlib only)

Run 2026-12-24T1427Z, piece (v) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`), first half:
for an integral `Y`, `φ : K(Y) → K` algebraic and a nonempty affine open `U` of `Y`, the sections of the normalization
over the preimage of `U` are the integral closure of `Γ(Y, U)` in `K` (Mathlib's `normalizationObjIso` and run
1227Z's `secIso`), whose fraction field is `K`; so the function field of the normalization is `K`.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory

variable {Y : Scheme} [IsIntegral Y] {K : Type} [Field K] (φ : Y.functionField ⟶ CommRingCat.of K)

/-- The algebra `Γ(Y, U) → K` through the generic point and `φ`. -/
noncomputable abbrev algU (U : Y.Opens) (hne : (U : Set Y).Nonempty) : Algebra Γ(Y, U) K :=
  ((Y.presheaf.germ U (genericPoint Y) (gen_mem U hne)) ≫ φ).hom.toAlgebra

/-- `Γ(Spec K, genMap⁻¹ U) ≃ K` as `Γ(Y, U)`-algebras (run 1227Z's `secIso`). -/
noncomputable def secAlgEquiv (U : Y.Opens) (hne : (U : Set Y).Nonempty) :
    letI := ((genMap φ).app U).hom.toAlgebra
    letI := algU φ U hne
    Γ(Spec (CommRingCat.of K), genMap φ ⁻¹ᵁ U) ≃ₐ[Γ(Y, U)] K :=
  letI := ((genMap φ).app U).hom.toAlgebra
  letI := algU φ U hne
  AlgEquiv.ofRingEquiv (f := (secIso φ U hne).commRingCatIsoToRingEquiv) fun x =>
    congrArg (fun f => f x) (congrArg CommRingCat.Hom.hom (app_secIso φ U hne))

/-- The sections of the normalization over `fromNormalization⁻¹ U` are the integral closure of `Γ(Y, U)` in `K`. -/
noncomputable def secNorm (U : Y.Opens) (hU : IsAffineOpen U) (hne : (U : Set Y).Nonempty) :
    letI := algU φ U hne
    Γ((genMap φ).normalization, (genMap φ).fromNormalization ⁻¹ᵁ U) ≃+* integralClosure Γ(Y, U) K :=
  letI := ((genMap φ).app U).hom.toAlgebra
  letI := algU φ U hne
  ((genMap φ).normalizationObjIso hU).commRingCatIsoToRingEquiv.trans
    (((secAlgEquiv φ U hne).subalgebraMap _).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv (secAlgEquiv φ U hne))).toRingEquiv)

theorem isFractionRing_ic [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [Algebra.IsAlgebraic Y.functionField K] (U : Y.Opens) (hU : IsAffineOpen U) (hne : (U : Set Y).Nonempty) :
    letI := algU φ U hne
    IsFractionRing (integralClosure Γ(Y, U) K) K := by
  let _ := algU φ U hne
  have : Nonempty U := ⟨⟨_, hne.some_mem⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have hst : IsScalarTower Γ(Y, U) Y.functionField K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hφ]; rfl
  have : Algebra.IsAlgebraic Γ(Y, U) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := Y.functionField)).mpr inferInstance
  have hinjK : ∀ x, algebraMap Γ(Y, U) K x = 0 → x = 0 := fun x hx => by
    rw [IsScalarTower.algebraMap_apply Γ(Y, U) Y.functionField K, map_eq_zero] at hx
    exact (IsFractionRing.injective Γ(Y, U) Y.functionField) (hx.trans (map_zero _).symm)
  exact integralClosure.isFractionRing_of_algebraic (A := Γ(Y, U)) (L := K) hinjK

/-- **The function field of the normalization of `Y` in `K` is `K`** (through the sections over the preimage of any
nonempty affine open `U`). -/
noncomputable def normFFEquiv [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [Algebra.IsAlgebraic Y.functionField K] (U : Y.Opens) (hU : IsAffineOpen U) (hne : (U : Set Y).Nonempty)
    [Nonempty ((genMap φ).fromNormalization ⁻¹ᵁ U)] :
    (genMap φ).normalization.functionField ≃+* K :=
  letI := algU φ U hne
  haveI := isFractionRing_ic φ hφ U hU hne
  haveI := functionField_isFractionRing_of_isAffineOpen _ _ (hU.preimage (genMap φ).fromNormalization)
  IsFractionRing.ringEquivOfRingEquiv (secNorm φ U hU hne)

/-- `normFFEquiv` on the germ of a section over `fromNormalization⁻¹ U`: its value in `K`. -/
theorem normFFEquiv_algebraMap [Algebra Y.functionField K] (hφ : algebraMap Y.functionField K = φ.hom)
    [Algebra.IsAlgebraic Y.functionField K] (U : Y.Opens) (hU : IsAffineOpen U) (hne : (U : Set Y).Nonempty)
    [Nonempty ((genMap φ).fromNormalization ⁻¹ᵁ U)]
    (s : Γ((genMap φ).normalization, (genMap φ).fromNormalization ⁻¹ᵁ U)) :
    letI := algU φ U hne
    normFFEquiv φ hφ U hU hne (algebraMap _ _ s) = ((secNorm φ U hU hne s : integralClosure Γ(Y, U) K) : K) := by
  let _ := algU φ U hne
  have := isFractionRing_ic φ hφ U hU hne
  have := functionField_isFractionRing_of_isAffineOpen _ _ (hU.preimage (genMap φ).fromNormalization)
  rw [normFFEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value in `K` of a section of the normalization over `fromNormalization⁻¹ U` is its pullback to `Spec K`
along `toNormalization`, read in `K` by `secIso`. -/
theorem secNorm_val (U : Y.Opens) (hU : IsAffineOpen U) (hne : (U : Set Y).Nonempty)
    (s : Γ((genMap φ).normalization, (genMap φ).fromNormalization ⁻¹ᵁ U)) :
    letI := algU φ U hne
    ((secNorm φ U hU hne s : integralClosure Γ(Y, U) K) : K) =
      (secIso φ U hne).hom ((genMap φ).toNormalization.appLE _ _
        (by rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]) s) := by
  have := congrArg (fun f => f s) (congrArg CommRingCat.Hom.hom ((genMap φ).normalizationObjIso_hom_val hU))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  rw [← this]
  rfl

end FFCurveFin
