import Closure.FFUnivHomeoSheaf

/-!
# Lowering a small locally ringed space to a smaller universe (general tool)

Run 2026-12-25T0227Z, the essential-image half of piece (v2) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`.
Mathlib only. A locally ringed space `X : LocallyRingedSpace.{max v w}` whose points and rings of sections are all
`v`-small has a lowering `lowerLRS X : LocallyRingedSpace.{v}` (points `Shrink X`, sections `Shrink`-ed).
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

variable (X : LocallyRingedSpace.{max v w}) [Small.{v} X] [∀ U : Opens X, Small.{v} (X.presheaf.obj (op U))]

/-- The shrunk space. -/
noncomputable def shrinkSpace : TopCat.{v} :=
  @TopCat.of (Shrink.{v} X) (TopologicalSpace.induced (equivShrink X).symm inferInstance)

/-- The shrunk space is homeomorphic to `X`. -/
noncomputable def shrinkHomeo : shrinkSpace.{w, v} X ≃ₜ X :=
  @Equiv.toHomeomorphOfIsInducing _ _ (TopologicalSpace.induced (equivShrink X).symm inferInstance) _
    (equivShrink X).symm ⟨rfl⟩

/-- The shrunk structure presheaf. -/
noncomputable def shrinkPresheaf : TopCat.Presheaf CommRingCat.{v} (shrinkSpace.{w, v} X) where
  obj W := CommRingCat.of (Shrink.{v} (X.presheaf.obj (op ((homeoOpens (shrinkHomeo.{w, v} X)).functor.obj W.unop))))
  map {W W'} i := CommRingCat.ofHom ((Shrink.ringEquiv _).symm.toRingHom.comp
    ((X.presheaf.map ((homeoOpens (shrinkHomeo.{w, v} X)).functor.map i.unop).op).hom.comp
      (Shrink.ringEquiv _).toRingHom))
  map_id W := by ext x; simp
  map_comp f g := by ext x; simp

/-- Lifting the shrunk presheaf gives back `X`'s presheaf (pulled back to the shrunk space). -/
noncomputable def shrinkCompUlift :
    shrinkPresheaf.{w, v} X ⋙ CommRingCat.uliftFunctor.{w, v} ≅
      (homeoOpens (shrinkHomeo.{w, v} X)).functor.op ⋙ X.presheaf :=
  NatIso.ofComponents (fun W => (ULift.ringEquiv.{v, w}.trans (Shrink.ringEquiv _)).toCommRingCatIso)
    (fun {W W'} i => by
      ext x
      change (Shrink.ringEquiv (X.presheaf.obj (op ((homeoOpens (shrinkHomeo.{w, v} X)).functor.obj W'.unop))))
        ((Shrink.ringEquiv _).symm _) = _
      rw [RingEquiv.apply_symm_apply]; rfl)

theorem isSheaf_shrinkPresheaf : (shrinkPresheaf.{w, v} X).IsSheaf := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ CommRingCat.uliftFunctor.{w, v}
  exact (Presheaf.isSheaf_of_iso_iff (shrinkCompUlift.{w, v} X)).mpr (isSheaf_homeo _ _ X.IsSheaf)

/-- The lift of a stalk of the shrunk presheaf is the stalk of `X`. -/
noncomputable def shrinkStalkIso (p : shrinkSpace.{w, v} X) :
    CommRingCat.uliftFunctor.{w, v}.obj ((shrinkPresheaf.{w, v} X).stalk p) ≅
      X.presheaf.stalk (shrinkHomeo.{w, v} X p) :=
  have : IsFiltered (AsSmall.{max v w} (OpenNhds p)ᵒᵖ) := IsFiltered.of_equivalence AsSmall.equiv
  have : HasColimitsOfShape (OpenNhds p)ᵒᵖ CommRingCat.{max v w} :=
    hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  preservesColimitIso CommRingCat.uliftFunctor.{w, v} ((OpenNhds.inclusion p).op ⋙ shrinkPresheaf.{w, v} X) ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (OpenNhds.inclusion p).op (shrinkCompUlift.{w, v} X)) ≪≫
    homeoStalkIso (shrinkHomeo.{w, v} X) X.presheaf p

theorem isLocalRing_shrink_stalk (p : shrinkSpace.{w, v} X) : IsLocalRing ((shrinkPresheaf.{w, v} X).stalk p) := by
  have : Nontrivial (ULift.{w} ((shrinkPresheaf.{w, v} X).stalk p)) :=
    (shrinkStalkIso.{w, v} X p).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : IsLocalRing (ULift.{w} ((shrinkPresheaf.{w, v} X).stalk p)) :=
    IsLocalRing.of_surjective' (shrinkStalkIso.{w, v} X p).inv.hom
      ((ConcreteCategory.bijective_of_isIso (shrinkStalkIso.{w, v} X p).inv).2)
  have : Nontrivial ((shrinkPresheaf.{w, v} X).stalk p) :=
    (ULift.ringEquiv.{v, w} (R := (shrinkPresheaf.{w, v} X).stalk p)).toEquiv.symm.nontrivial
  exact IsLocalRing.of_surjective' (ULift.ringEquiv.{v, w} (R := (shrinkPresheaf.{w, v} X).stalk p)).toRingHom
    (ULift.ringEquiv.{v, w} (R := (shrinkPresheaf.{w, v} X).stalk p)).surjective

/-- **The lowering of a small locally ringed space.** -/
noncomputable def lowerLRS : LocallyRingedSpace.{v} where
  carrier := shrinkSpace.{w, v} X
  presheaf := shrinkPresheaf.{w, v} X
  IsSheaf := isSheaf_shrinkPresheaf.{w, v} X
  isLocalRing := isLocalRing_shrink_stalk.{w, v} X

/-- Points of the lift of the lowering are points of `X`. -/
noncomputable def liftLowerHomeo : liftLRS.{w, v} (lowerLRS.{w, v} X) ≃ₜ X :=
  (Homeomorph.ulift.{w, v} (X := shrinkSpace.{w, v} X)).trans (shrinkHomeo.{w, v} X)

/-- The carrier isomorphism. -/
noncomputable def liftLowerTop :
    (liftLRS.{w, v} (lowerLRS.{w, v} X)).carrier ≅ X.carrier :=
  TopCat.isoOfHomeo (liftLowerHomeo.{w, v} X)

theorem liftLower_opens_eq (U : Opens X) :
    (homeoOpens (shrinkHomeo.{w, v} X)).functor.obj ((opensEquiv.{w, v} (shrinkSpace.{w, v} X)).functor.obj
      ((Opens.map (liftLowerTop.{w, v} X).hom).obj U)) = U :=
  Opens.ext (Set.ext fun x => by
    change (shrinkHomeo.{w, v} X) ((shrinkHomeo.{w, v} X).symm x) ∈ U ↔ x ∈ U
    rw [Homeomorph.apply_symm_apply])

/-- The composite of the opens maps is the identity (a thin category). -/
noncomputable def liftLowerOpensIso :
    ((Opens.map (liftLowerTop.{w, v} X).hom).op ⋙ (opensEquiv.{w, v} (shrinkSpace.{w, v} X)).functor.op) ⋙
      (homeoOpens (shrinkHomeo.{w, v} X)).functor.op ≅ 𝟭 (Opens X)ᵒᵖ :=
  NatIso.ofComponents (fun U => eqToIso (congrArg op (liftLower_opens_eq.{w, v} X U.unop)))
    (fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The sheaf isomorphism. -/
noncomputable def liftLowerPresheaf :
    (liftLowerTop.{w, v} X).hom _* (liftLRS.{w, v} (lowerLRS.{w, v} X)).presheaf ≅ X.presheaf :=
  Functor.isoWhiskerLeft ((Opens.map (liftLowerTop.{w, v} X).hom).op ⋙
      (opensEquiv.{w, v} (shrinkSpace.{w, v} X)).functor.op) (shrinkCompUlift.{w, v} X) ≪≫
    Functor.isoWhiskerRight (liftLowerOpensIso.{w, v} X) X.presheaf ≪≫ Functor.leftUnitor X.presheaf

/-- **The lift of the lowering is `X`.** -/
noncomputable def liftLowerIso : liftLRS.{w, v} (lowerLRS.{w, v} X) ≅ X :=
  LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.forgetToPresheafedSpace.preimageIso
    (PresheafedSpace.isoOfComponents (liftLowerTop.{w, v} X) (liftLowerPresheaf.{w, v} X)))

end FFUniv
