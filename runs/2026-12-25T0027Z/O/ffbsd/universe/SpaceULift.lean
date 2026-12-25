import Closure.FFUnivRingULift

/-!
# The universe lift of a locally ringed space (general tool)

Run 2026-12-25T0027Z, option (a) of piece (v2) of `../UNIVERSE_ROUTE.md`, second step. Mathlib only. For a
topological space `X : TopCat.{v}`, the lifted space `TopCat.uliftFunctor.obj X` (points `ULift X`):

* `opensEquiv`: its opens are the opens of `X` (`Homeomorph.ulift.opensCongr`), and the equivalence is a dense
  subsite for the two Grothendieck topologies (instance), so sheaves move along it;
* `liftPresheaf F = opensEquiv.functor.op ⋙ F ⋙ CommRingCat.uliftFunctor`, **`isSheaf_liftPresheaf`**;
* `nhdsFunctor x` (an equivalence of neighbourhood categories) and **`stalkIso`**: the stalk of the lift at `up x` is
  the lift of the stalk at `x` (`Functor.Final.colimitIso` and preservation of filtered colimits);
* `isLocalRing_stalk`, and **`liftLRS : LocallyRingedSpace.{v} → LocallyRingedSpace.{max v w}`**.

Open (next pieces of (v2)): morphisms (the functor), `liftLRS (Spec R) ≅ Spec (ULift R)`, restriction to opens, hence
the lift of a scheme.
-/

universe w v

open CategoryTheory Limits TopologicalSpace

namespace FFUniv

variable (X : TopCat.{v})

/-- Opens of the lifted space are opens of the space. -/
noncomputable def opensEquiv : Opens (TopCat.uliftFunctor.{w, v}.obj X) ≌ Opens X :=
  (Homeomorph.ulift.{w, v} (X := X)).opensCongr.equivalence

theorem mem_opensEquiv (V : Opens (TopCat.uliftFunctor.{w, v}.obj X)) (x : X) :
    x ∈ (opensEquiv.{w, v} X).functor.obj V ↔ ULift.up x ∈ V := by
  simp only [opensEquiv, Homeomorph.opensCongr]
  exact Iff.rfl

theorem mem_opensEquiv_inverse (W : Opens X) (x : TopCat.uliftFunctor.{w, v}.obj X) :
    x ∈ (opensEquiv.{w, v} X).inverse.obj W ↔ x.down ∈ W := by
  simp only [opensEquiv, Homeomorph.opensCongr]
  exact Iff.rfl

instance : (opensEquiv.{w, v} X).functor.IsDenseSubsite
    (Opens.grothendieckTopology (TopCat.uliftFunctor.{w, v}.obj X)) (Opens.grothendieckTopology X) where
  functorPushforward_mem_iff {V S} := by
    simp only [Opens.mem_grothendieckTopology, Sieve.mem_functorPushforward_functor]
    constructor
    · intro H x hxV
      obtain ⟨W, f, hS, hxW⟩ := H x.down ((mem_opensEquiv X V x.down).mpr hxV)
      exact ⟨_, _, hS, (mem_opensEquiv_inverse X W x).mpr hxW⟩
    · intro H x hx
      obtain ⟨W, f, hS, hxW⟩ := H (ULift.up x) ((mem_opensEquiv X V x).mp hx)
      refine ⟨_, (opensEquiv.{w, v} X).functor.map f, ?_, (mem_opensEquiv X W x).mpr hxW⟩
      convert S.downward_closed hS ((opensEquiv.{w, v} X).unitInv.app W) using 1

/-- The lifted structure presheaf: `U ↦ ULift (F (U ↓))`. -/
noncomputable def liftPresheaf (F : TopCat.Presheaf CommRingCat.{v} X) :
    TopCat.Presheaf CommRingCat.{max v w} (TopCat.uliftFunctor.{w, v}.obj X) :=
  (opensEquiv.{w, v} X).functor.op ⋙ F ⋙ CommRingCat.uliftFunctor.{w, v}

/-- **The lift of a sheaf of rings on `X` is a sheaf of rings on the lifted space.** -/
theorem isSheaf_liftPresheaf (F : TopCat.Presheaf CommRingCat.{v} X) (h : F.IsSheaf) :
    (liftPresheaf.{w, v} X F).IsSheaf :=
  (opensEquiv.{w, v} X).functor.op_comp_isSheaf (Opens.grothendieckTopology (TopCat.uliftFunctor.{w, v}.obj X))
    (Opens.grothendieckTopology X) ⟨_, CommRingCat.isSheaf_comp_uliftFunctor X F h⟩

variable {X}

/-- The point `x` of `X` in the lifted space. -/
abbrev up (x : X) : TopCat.uliftFunctor.{w, v}.obj X := ULift.up x

/-- Neighbourhoods of `up x` in the lifted space are neighbourhoods of `x`. -/
noncomputable def nhdsFunctor (x : X) : OpenNhds (up.{w, v} x) ⥤ OpenNhds x where
  obj U := ⟨(opensEquiv.{w, v} X).functor.obj U.1, (mem_opensEquiv X U.1 x).mpr U.2⟩
  map f := (opensEquiv.{w, v} X).functor.map f

instance (x : X) : (nhdsFunctor.{w, v} x).Full where
  map_surjective {U V} f := ⟨homOfLE (fun y hy => by
    have := (leOfHom f) ((mem_opensEquiv X U.1 y.down).mpr hy)
    exact (mem_opensEquiv X V.1 y.down).mp this), Subsingleton.elim _ _⟩

instance (x : X) : (nhdsFunctor.{w, v} x).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance (x : X) : (nhdsFunctor.{w, v} x).EssSurj where
  mem_essImage W := ⟨⟨(opensEquiv.{w, v} X).inverse.obj W.1, (mem_opensEquiv_inverse X W.1 _).mpr W.2⟩,
    ⟨⟨homOfLE (fun y hy => by
        have h1 := (mem_opensEquiv X ((opensEquiv.{w, v} X).inverse.obj W.1) y).mp hy
        exact (mem_opensEquiv_inverse X W.1 _).mp h1),
      homOfLE (fun y hy => by
        refine (mem_opensEquiv X ((opensEquiv.{w, v} X).inverse.obj W.1) y).mpr ?_
        exact (mem_opensEquiv_inverse X W.1 _).mpr hy), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

instance (x : X) : (nhdsFunctor.{w, v} x).IsEquivalence where

/-- **The stalk of the lifted sheaf at `up x` is the lift of the stalk at `x`.** -/
noncomputable def stalkIso (F : TopCat.Presheaf CommRingCat.{v} X) (x : X) :
    (liftPresheaf.{w, v} X F).stalk (up.{w, v} x) ≅ CommRingCat.uliftFunctor.{w, v}.obj (F.stalk x) :=
  have : IsFiltered (AsSmall.{max v w} (OpenNhds x)ᵒᵖ) := IsFiltered.of_equivalence AsSmall.equiv
  have : HasColimitsOfShape (OpenNhds x)ᵒᵖ CommRingCat.{max v w} :=
    hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  (Functor.Final.colimitIso (nhdsFunctor.{w, v} x).op
      ((OpenNhds.inclusion x).op ⋙ F ⋙ CommRingCat.uliftFunctor.{w, v})) ≪≫
    (preservesColimitIso CommRingCat.uliftFunctor.{w, v} ((OpenNhds.inclusion x).op ⋙ F)).symm

/-- **The lifted stalks of a sheaf with local stalks are local.** -/
theorem isLocalRing_stalk (F : TopCat.Presheaf CommRingCat.{v} X) (x : X) [IsLocalRing (F.stalk x)] :
    IsLocalRing ((liftPresheaf.{w, v} X F).stalk (up.{w, v} x)) :=
  have : Nontrivial (CommRingCat.uliftFunctor.{w, v}.obj (F.stalk x)) := by
    change Nontrivial (ULift.{w} (F.stalk x)); infer_instance
  have : Nontrivial ((liftPresheaf.{w, v} X F).stalk (up.{w, v} x)) :=
    (stalkIso.{w, v} F x).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  IsLocalRing.of_surjective' (stalkIso.{w, v} F x).inv.hom
    ((ConcreteCategory.bijective_of_isIso (stalkIso.{w, v} F x).inv).2)

/-- **The universe lift of a locally ringed space.** -/
noncomputable def liftLRS (Y : AlgebraicGeometry.LocallyRingedSpace.{v}) :
    AlgebraicGeometry.LocallyRingedSpace.{max v w} where
  carrier := TopCat.uliftFunctor.{w, v}.obj Y.carrier
  presheaf := liftPresheaf.{w, v} Y.carrier Y.presheaf
  IsSheaf := isSheaf_liftPresheaf.{w, v} Y.carrier Y.presheaf Y.IsSheaf
  isLocalRing y := isLocalRing_stalk.{w, v} Y.presheaf y.down

end FFUniv
