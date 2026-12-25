import Closure.FFUnivSpaceULift

/-!
# The universe lift of locally ringed spaces on morphisms: a fully faithful functor (general tool)

Run 2026-12-25T0227Z, piece (v2) option (a) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`, third step.
Mathlib only.
-/

universe w v u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite

namespace FFUniv

variable {X : TopCat.{v}}

/-- The germ of the lifted presheaf, followed by `stalkIso`, is the lift of the germ. -/
theorem germ_stalkIso_hom (F : TopCat.Presheaf CommRingCat.{v} X) (V : Opens (TopCat.uliftFunctor.{w, v}.obj X))
    (x : X) (hx : up.{w, v} x ∈ V) :
    (liftPresheaf.{w, v} X F).germ V (up.{w, v} x) hx ≫ (stalkIso.{w, v} F x).hom =
      CommRingCat.uliftFunctor.{w, v}.map (F.germ ((opensEquiv.{w, v} X).functor.obj V) x
        ((mem_opensEquiv X V x).mpr hx)) := by
  have : IsFiltered (AsSmall.{max v w} (OpenNhds x)ᵒᵖ) := IsFiltered.of_equivalence AsSmall.equiv
  have : HasColimitsOfShape (OpenNhds x)ᵒᵖ CommRingCat.{max v w} :=
    hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  let G := (OpenNhds.inclusion x).op ⋙ F ⋙ CommRingCat.uliftFunctor.{w, v}
  show colimit.ι ((nhdsFunctor.{w, v} x).op ⋙ G) (op (⟨V, hx⟩ : OpenNhds (up.{w, v} x))) ≫
      ((Functor.Final.colimitIso (nhdsFunctor.{w, v} x).op G).hom ≫
        (preservesColimitIso CommRingCat.uliftFunctor.{w, v} ((OpenNhds.inclusion x).op ⋙ F)).inv) = _
  rw [Functor.Final.ι_colimitIso_hom_assoc (nhdsFunctor.{w, v} x).op G]
  exact ι_preservesColimitIso_inv CommRingCat.uliftFunctor.{w, v} ((OpenNhds.inclusion x).op ⋙ F)
    (op (⟨(opensEquiv.{w, v} X).functor.obj V, (mem_opensEquiv X V x).mpr hx⟩ : OpenNhds x))

/-- The lift of a local ring map is local. -/
theorem isLocalHom_uliftFunctor_map {R S : CommRingCat.{v}} (g : R ⟶ S) [IsLocalHom g.hom] :
    IsLocalHom (CommRingCat.uliftFunctor.{w, v}.map g).hom := by
  refine ⟨fun a ha => ?_⟩
  have h1 : IsUnit (g.hom a.down) := ha.map (ULift.ringEquiv.{v, w} (R := S)).toRingHom
  exact (IsLocalHom.map_nonunit _ h1).map (ULift.ringEquiv.{v, w} (R := R)).symm.toRingHom

/-- A ring map whose lift is local is local. -/
theorem isLocalHom_of_uliftFunctor_map {R S : CommRingCat.{v}} (g : R ⟶ S)
    (hg : IsLocalHom (CommRingCat.uliftFunctor.{w, v}.map g).hom) : IsLocalHom g.hom := by
  refine ⟨fun a ha => ?_⟩
  have h1 : IsUnit ((CommRingCat.uliftFunctor.{w, v}.map g).hom (ULift.up a)) :=
    ha.map (ULift.ringEquiv.{v, w} (R := S)).symm.toRingHom
  exact (IsLocalHom.map_nonunit _ h1).map (ULift.ringEquiv.{v, w} (R := R)).toRingHom

variable {Y Z : LocallyRingedSpace.{v}}

/-- The lifted sheaf map of a morphism of the underlying presheafed spaces. -/
noncomputable def liftC (f : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) :
    (liftLRS.{w, v} Z).presheaf ⟶ (TopCat.uliftFunctor.{w, v}.map f.base) _* (liftLRS.{w, v} Y).presheaf :=
  Functor.whiskerLeft (opensEquiv.{w, v} Z.carrier).functor.op
    (Functor.whiskerRight f.c CommRingCat.uliftFunctor.{w, v})

theorem liftC_app (f : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (V) :
    (liftC.{w, v} f).app V = CommRingCat.uliftFunctor.{w, v}.map
      (f.c.app (op ((opensEquiv.{w, v} Z.carrier).functor.obj V.unop))) := rfl

/-- The lifted morphism of presheafed spaces. -/
noncomputable def liftPHom (f : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) :
    (liftLRS.{w, v} Y).toPresheafedSpace ⟶ (liftLRS.{w, v} Z).toPresheafedSpace where
  base := TopCat.uliftFunctor.{w, v}.map f.base
  c := liftC.{w, v} f

/-- The point of `Y` under a point of the lift (a name, so that rewriting motives type-check). -/
def downPt (y : liftLRS.{w, v} Y) : Y := ULift.down (y : ULift.{w} Y)

/-- `stalkIso` at a point of the lift of a locally ringed space. -/
noncomputable def stalkIsoL (y : liftLRS.{w, v} Y) :
    (liftLRS.{w, v} Y).presheaf.stalk y ≅ CommRingCat.uliftFunctor.{w, v}.obj (Y.presheaf.stalk (downPt y)) :=
  stalkIso.{w, v} Y.presheaf (downPt y)

theorem germ_stalkIsoL_hom (y : liftLRS.{w, v} Y) (V : Opens (liftLRS.{w, v} Y)) (hy : y ∈ V) :
    (liftLRS.{w, v} Y).presheaf.germ V y hy ≫ (stalkIsoL.{w, v} y).hom =
      CommRingCat.uliftFunctor.{w, v}.map (Y.presheaf.germ ((opensEquiv.{w, v} Y.carrier).functor.obj V) (downPt y)
        ((mem_opensEquiv Y.carrier V _).mpr hy)) :=
  germ_stalkIso_hom.{w, v} Y.presheaf V (downPt y) hy

/-- A map of rings that is conjugate, by isomorphisms, to a local map is local. -/
theorem isLocalHom_of_comm {A B C D : CommRingCat.{u}} (f : A ⟶ B) (g : C ⟶ D) (i : A ≅ C) (j : B ≅ D)
    (h : f ≫ j.hom = i.hom ≫ g) (hg : IsLocalHom g.hom) : IsLocalHom f.hom := by
  obtain rfl : f = i.hom ≫ g ≫ j.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [CommRingCat.hom_comp]
  infer_instance

/-- The converse direction of `isLocalHom_of_comm`. -/
theorem isLocalHom_of_comm' {A B C D : CommRingCat.{u}} (f : A ⟶ B) (g : C ⟶ D) (i : A ≅ C) (j : B ≅ D)
    (h : f ≫ j.hom = i.hom ≫ g) (hf : IsLocalHom f.hom) : IsLocalHom g.hom :=
  isLocalHom_of_comm g f i.symm j.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]) hf

/-- **The stalk maps of the lift are the lifts of the stalk maps** (through `stalkIsoL`). -/
theorem stalkMap_liftPHom (f : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (y : liftLRS.{w, v} Y) :
    (liftPHom.{w, v} f).stalkMap y ≫ (stalkIsoL.{w, v} y).hom =
      (stalkIsoL.{w, v} ((liftPHom.{w, v} f).base y)).hom ≫
        CommRingCat.uliftFunctor.{w, v}.map (f.stalkMap (downPt y)) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  have h1 := PresheafedSpace.stalkMap_germ (liftPHom.{w, v} f) V y hV
  have h2 := germ_stalkIsoL_hom.{w, v} y ((Opens.map (liftPHom.{w, v} f).base).obj V) hV
  have h3 := germ_stalkIsoL_hom.{w, v} ((liftPHom.{w, v} f).base y) V hV
  have h4 := PresheafedSpace.stalkMap_germ f ((opensEquiv.{w, v} Z.carrier).functor.obj V) (downPt y)
    ((mem_opensEquiv Z.carrier V _).mpr hV)
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, h3]
  refine Eq.trans ?_ ((congrArg CommRingCat.uliftFunctor.{w, v}.map h4).symm.trans (Functor.map_comp _ _ _))
  exact (CommRingCat.uliftFunctor.{w, v}.map_comp _ _).symm

/-- **The universe lift of a morphism of locally ringed spaces.** -/
noncomputable def liftHom (f : Y ⟶ Z) : liftLRS.{w, v} Y ⟶ liftLRS.{w, v} Z where
  toHom := liftPHom.{w, v} f.toHom
  prop y := by
    exact isLocalHom_of_comm _ _ _ _ (stalkMap_liftPHom.{w, v} f.toHom y)
      (isLocalHom_uliftFunctor_map.{w, v} (f.stalkMap (downPt y)))

/-- **The universe lift functor of locally ringed spaces.** -/
noncomputable def liftFunctor : LocallyRingedSpace.{v} ⥤ LocallyRingedSpace.{max v w} where
  obj := liftLRS.{w, v}
  map := liftHom.{w, v}
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The point of the lift over a point of `Y`. -/
def upPt (x : Y) : liftLRS.{w, v} Y := (ULift.up x : ULift.{w} Y)

/-- The morphism of presheafed spaces under a morphism of the lifts. -/
noncomputable def prePHom (g : liftLRS.{w, v} Y ⟶ liftLRS.{w, v} Z) :
    Y.toPresheafedSpace ⟶ Z.toPresheafedSpace where
  base := TopCat.uliftFunctorFullyFaithful.preimage g.base
  c :=
    { app := fun W => CommRingCat.fullyFaithfulUliftFunctor.{w, v}.preimage
        (g.c.app (op ((opensEquiv.{w, v} Z.carrier).inverse.obj W.unop)))
      naturality := fun W W' i => CommRingCat.uliftFunctor.{w, v}.map_injective (by
        simp only [Functor.map_comp]
        exact g.c.naturality ((opensEquiv.{w, v} Z.carrier).inverse.map i.unop).op) }

theorem liftPHom_prePHom (g : liftLRS.{w, v} Y ⟶ liftLRS.{w, v} Z) :
    liftPHom.{w, v} (prePHom.{w, v} g) = g.toHom := rfl

/-- The morphism of locally ringed spaces under a morphism of the lifts. -/
noncomputable def preHom (g : liftLRS.{w, v} Y ⟶ liftLRS.{w, v} Z) : Y ⟶ Z where
  toHom := prePHom.{w, v} g
  prop x := by
    have h : g.toHom.stalkMap (upPt.{w, v} x) ≫ (stalkIsoL.{w, v} (upPt.{w, v} x)).hom =
        (stalkIsoL.{w, v} (g.base (upPt.{w, v} x))).hom ≫
          CommRingCat.uliftFunctor.{w, v}.map ((prePHom.{w, v} g).stalkMap x) :=
      stalkMap_liftPHom.{w, v} (prePHom.{w, v} g) (upPt.{w, v} x)
    exact isLocalHom_of_uliftFunctor_map.{w, v} _ (isLocalHom_of_comm' _ _ _ _ h (g.prop _))

/-- **The universe lift of locally ringed spaces is fully faithful.** -/
noncomputable def fullyFaithfulLiftFunctor : (liftFunctor.{w, v}).FullyFaithful where
  preimage := preHom.{w, v}
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (liftFunctor.{w, v}).Full := fullyFaithfulLiftFunctor.full

instance : (liftFunctor.{w, v}).Faithful := fullyFaithfulLiftFunctor.faithful

end FFUniv
