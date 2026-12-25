import Closure.FFUnivSpecULift

/-!
# The universe lift of schemes (general tool)

Run 2026-12-25T0227Z, the end of piece (v2) option (a) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`.
Mathlib only. The lift of locally ringed spaces preserves open immersions (`isOpenImmersion_liftHom`), so the lift
of a scheme is a scheme (charts: `specIso`), and `schemeLift : Scheme.{v} ⥤ Scheme.{max v w}` is fully faithful.
-/

universe w v u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

variable {Y Z : LocallyRingedSpace.{v}}

theorem liftHom_base_apply (f : Y ⟶ Z) (y : liftLRS.{w, v} Y) :
    downPt ((liftHom.{w, v} f).base y) = f.base (downPt y) := rfl

/-- **The lift of an open immersion is an open immersion.** -/
instance isOpenImmersion_liftHom (f : Y ⟶ Z) [LocallyRingedSpace.IsOpenImmersion f] :
    LocallyRingedSpace.IsOpenImmersion (liftHom.{w, v} f) := by
  have hb : IsOpenEmbedding (liftHom.{w, v} f).base := by
    have e : ⇑(liftHom.{w, v} f).base = ⇑(Homeomorph.ulift.{w, v} (X := Z)).symm ∘ ⇑f.base ∘
        ⇑(Homeomorph.ulift.{w, v} (X := Y)) := rfl
    rw [e]
    exact (Homeomorph.isOpenEmbedding _).comp
      (((inferInstance : LocallyRingedSpace.IsOpenImmersion f).base_open).comp (Homeomorph.isOpenEmbedding _))
  have : ∀ y, IsIso ((liftHom.{w, v} f).stalkMap y) := fun y => by
    have h := stalkMap_liftPHom.{w, v} f.toHom y
    have hf : IsIso (PresheafedSpace.Hom.stalkMap f.toHom (downPt y)) :=
      LocallyRingedSpace.IsOpenImmersion.stalk_iso f (downPt y)
    have : IsIso ((liftPHom.{w, v} f.toHom).stalkMap y ≫ (stalkIsoL.{w, v} y).hom) := by
      rw [h]
      exact IsIso.comp_isIso' inferInstance (@Functor.map_isIso _ _ _ _ _ _ CommRingCat.uliftFunctor.{w, v} _ hf)
    have : IsIso ((liftHom.{w, v} f).stalkMap y ≫ (stalkIsoL.{w, v} y).hom) := this
    exact IsIso.of_isIso_comp_right _ (stalkIsoL.{w, v} y).hom
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hb

theorem iso_hom_inv_base_apply {A B : LocallyRingedSpace.{u}} (e : A ≅ B) (a : A) :
    e.inv.base (e.hom.base a) = a := by
  change (e.hom ≫ e.inv).base a = a
  rw [e.hom_inv_id]; rfl

/-- **The universe lift of a scheme.** -/
noncomputable def liftScheme (X : Scheme.{v}) : Scheme.{max v w} :=
  LocallyRingedSpace.IsOpenImmersion.scheme (liftLRS.{w, v} X.toLocallyRingedSpace) (fun y => by
    obtain ⟨U, R, ⟨e⟩⟩ := X.local_affine (downPt y)
    let f : Spec.toLocallyRingedSpace.obj (op R) ⟶ X.toLocallyRingedSpace :=
      e.inv ≫ X.toLocallyRingedSpace.ofRestrict _
    have : LocallyRingedSpace.IsOpenImmersion f := inferInstance
    have hl : LocallyRingedSpace.IsOpenImmersion (liftHom.{w, v} f) := inferInstance
    refine ⟨CommRingCat.uliftFunctor.{w, v}.obj R, (specIso.{w, v} R).inv ≫ liftHom.{w, v} f, ?_,
      @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ (specIso.{w, v} R).inv inferInstance _ hl⟩
    let pt : X.toLocallyRingedSpace.restrict U.isOpenEmbedding := ⟨downPt y, U.2⟩
    let z := e.hom.base pt
    have hz : f.base z = downPt y := by
      change (X.toLocallyRingedSpace.ofRestrict _).base ((e.hom ≫ e.inv).base pt) = downPt y
      rw [e.hom_inv_id]; rfl
    refine ⟨(specIso.{w, v} R).hom.base (upPt.{w, v} z), ?_⟩
    change (liftHom.{w, v} f).base ((specIso.{w, v} R).inv.base ((specIso.{w, v} R).hom.base (upPt.{w, v} z))) = y
    rw [iso_hom_inv_base_apply]
    exact congrArg (ULift.up.{w}) hz)

/-- **The universe lift functor of schemes.** -/
noncomputable def schemeLift : Scheme.{v} ⥤ Scheme.{max v w} where
  obj := liftScheme.{w, v}
  map f := Scheme.Hom.mk (liftHom.{w, v} f.toLRSHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On locally ringed spaces it is `liftFunctor`. -/
noncomputable def schemeLiftCompForget :
    schemeLift.{w, v} ⋙ Scheme.forgetToLocallyRingedSpace ≅
      Scheme.forgetToLocallyRingedSpace ⋙ liftFunctor.{w, v} :=
  Iso.refl _

/-- **The universe lift of schemes is fully faithful.** -/
noncomputable def fullyFaithfulSchemeLift : (schemeLift.{w, v}).FullyFaithful where
  preimage g := Scheme.Hom.mk (preHom.{w, v} g.toLRSHom)
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (schemeLift.{w, v}).Full := fullyFaithfulSchemeLift.full

instance : (schemeLift.{w, v}).Faithful := fullyFaithfulSchemeLift.faithful

/-- **The universe lift of `Spec R` is `Spec (ULift R)`, as schemes.** -/
noncomputable def schemeSpecIso (R : CommRingCat.{v}) :
    schemeLift.{w, v}.obj (Spec R) ≅ Spec (CommRingCat.uliftFunctor.{w, v}.obj R) :=
  Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso (specIso.{w, v} R)

end FFUniv
