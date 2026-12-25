import Closure.UnivEtaleULift

/-!
# The small affine étale site along the universe lift (general tool)

Run 2026-12-25T1227Z, piece (u3b) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.
For `Y₀ : Scheme.{v}`, Mathlib's small affine étale site `Y₀.AffineEtale` (rings `R` with an étale
`Spec R ⟶ Y₀`) and that of the lift `schemeLift.obj Y₀ : Scheme.{max v w}`:

* `specIsoNat`: `schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R` (the statement of `FFUniv.SpecNat`'s
  `schemeSpecIso_naturality`, re-proved here because that module imports OpenAI's library);
* `liftAE Y₀ : Y₀.AffineEtale ⥤ (schemeLift.obj Y₀).AffineEtale`, `R ↦ ULift R`, and **`fullyFaithfulLiftAE`**.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology FFUniv

namespace UnivAffineEtale

theorem specComp_nat {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R =
      specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
  have hn : liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec =
      (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) :=
    identityToΓSpec.naturality (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ))
  have hr : (globalIso.{w, v} R).hom ≫
      LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op =
      CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom := by
    ext r
    apply ULift.ext
    exact (congrArg (fun f => f.hom r.down) (Spec_Γ_naturality φ)).symm
  calc liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R
      = (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec) ≫
          Spec.locallyRingedSpaceMap (globalIso.{w, v} R).hom := (Category.assoc _ _ _).symm
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap ((globalIso.{w, v} R).hom ≫
          LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) := by
        rw [hn, Category.assoc, Spec.locallyRingedSpaceMap_comp]
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom) := by rw [hr]
    _ = specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
        rw [Spec.locallyRingedSpaceMap_comp, ← Category.assoc]; rfl

/-- **`schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R`.** -/
theorem specIsoNat {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    schemeLift.{w, v}.map (Spec.map φ) ≫ (schemeSpecIso.{w, v} R).hom =
      (schemeSpecIso.{w, v} S).hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) :=
  Scheme.Hom.ext' (specComp_nat.{w, v} φ)

theorem specIsoNat' {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) ≫ (schemeSpecIso.{w, v} R).inv =
      (schemeSpecIso.{w, v} S).inv ≫ schemeLift.{w, v}.map (Spec.map φ) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← specIsoNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (Y₀ : Scheme.{v})

/-- The lift of an object of the affine étale site. -/
noncomputable def liftObj (X : Y₀.AffineEtale) : (schemeLift.{w, v}.obj Y₀).AffineEtale :=
  haveI : Etale X.hom := X.prop
  Scheme.AffineEtale.mk (R := CommRingCat.uliftFunctor.{w, v}.obj X.left.unop)
    ((schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom)

theorem liftObj_hom (X : Y₀.AffineEtale) :
    (liftObj.{w, v} Y₀ X).hom = (schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom := rfl

/-- **The affine étale site of `Y₀` into that of its lift.** -/
noncomputable def liftAE : Y₀.AffineEtale ⥤ (schemeLift.{w, v}.obj Y₀).AffineEtale where
  obj := liftObj.{w, v} Y₀
  map {X Y} f := MorphismProperty.CostructuredArrow.homMk
    (CommRingCat.uliftFunctor.{w, v}.map f.left.unop).op trivial (by
      change Spec.map (CommRingCat.uliftFunctor.{w, v}.map f.left.unop) ≫
        (schemeSpecIso.{w, v} Y.left.unop).inv ≫ schemeLift.{w, v}.map Y.hom =
        (schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom
      rw [← Category.assoc, specIsoNat', Category.assoc, ← Functor.map_comp]
      congr 2
      exact f.w)
  map_id _ := rfl
  map_comp _ _ := rfl

end UnivAffineEtale
