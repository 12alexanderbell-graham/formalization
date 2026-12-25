import Closure.UnivSepUlift
import Closure.UnivExtInj

/-!
# Sheaves with small values come from the smaller universe; subobjects (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u2c), second half, of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md`. For a small
site `C : Type v` and `ul J : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{max v w}`:

* `shrinkP P`, `shrinkPIso`: a presheaf of `AddCommGrpCat.{max v w}` with `v`-small values is
  `shrinkP P ⋙ uliftFunctor` (Mathlib's `GrpCat.shrinkFunctor`, for abelian groups);
* `shrinkS T`, **`shrinkSIso`**: the same for sheaves (`Presheaf.isSheaf_of_isSheaf_comp`: the lift reflects limits);
* **`subobjectsFrom_ul`**: every subobject of `(ul J).obj G` comes from a morphism of `Sheaf J AddCommGrpCat.{v}`
  (its values inject into `ULift (G(X))`, so they are small): the hypothesis `UnivExtInj.SubobjectsFrom`;
* **`preservesInjectiveObjects_ul`**: `ul J` preserves injective objects (`UnivExtInj` with `isSeparator_ul`);
* **`extEquivUl`**: `Ext X Y n ≃+ Ext ((ul J).obj X) ((ul J).obj Y) n` for all abelian sheaves `X Y` on `(C, J)` and
  every `n`: abelian sheaf cohomology on a small site does not depend on the universe of the values.
-/

open CategoryTheory Limits GrothendieckTopology Opposite UnivSheafUlift UnivSepUlift Abelian

universe w v

namespace UnivSubUlift

noncomputable section

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-- A presheaf of abelian groups with `v`-small values, shrunk to `AddCommGrpCat.{v}`. -/
@[simps]
def shrinkP (P : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) [∀ X, Small.{v} (P.obj X)] : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj X := AddCommGrpCat.of (Shrink.{v} (P.obj X))
  map f := AddCommGrpCat.ofHom
    ((Shrink.addEquiv.symm.toAddMonoidHom.comp (P.map f).hom).comp Shrink.addEquiv.toAddMonoidHom)
  map_id X := by ext x; simp
  map_comp f g := by ext x; simp

/-- `shrinkP P ⋙ uliftFunctor ≅ P`. -/
def shrinkPIso (P : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) [∀ X, Small.{v} (P.obj X)] : shrinkP.{w} P ⋙ UL.{w} ≅ P :=
  NatIso.ofComponents (fun X => AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans Shrink.addEquiv)) (by
    intro X Y f
    ext x
    exact Shrink.addEquiv.apply_symm_apply _)

/-- A sheaf with `v`-small values, shrunk to `AddCommGrpCat.{v}`. -/
def shrinkS (T : Sheaf J AddCommGrpCat.{max v w}) [∀ X, Small.{v} (T.obj.obj X)] : Sheaf J AddCommGrpCat.{v} :=
  ⟨shrinkP.{w} T.obj, Presheaf.isSheaf_of_isSheaf_comp J _ UL.{w}
    ((Presheaf.isSheaf_of_iso_iff (shrinkPIso.{w} T.obj)).2 T.property)⟩

/-- **A sheaf with `v`-small values is in the image of `ul J`.** -/
def shrinkSIso (T : Sheaf J AddCommGrpCat.{max v w}) [∀ X, Small.{v} (T.obj.obj X)] :
    (ul.{w} J).obj (shrinkS.{w} J T) ≅ T :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso (shrinkPIso.{w} T.obj)

/-- **Every subobject of `(ul J).obj G` comes from `Sheaf J AddCommGrpCat.{v}`.** -/
theorem subobjectsFrom_ul (G : Sheaf J AddCommGrpCat.{v}) : UnivExtInj.SubobjectsFrom (ul.{w} J) G := by
  intro A
  have hmP : Mono ((sheafToPresheaf J _).map A.arrow) := inferInstance
  rw [NatTrans.mono_iff_mono_app] at hmP
  have : ∀ X, Small.{v} ((Subobject.underlying.obj A).obj.obj X) := fun X => by
    have : Small.{v} (((sheafToPresheaf J AddCommGrpCat.{max v w}).obj ((ul.{w} J).obj G)).obj X) :=
      inferInstanceAs (Small.{v} (ULift.{w} (G.obj.obj X)))
    exact small_of_injective ((AddCommGrpCat.mono_iff_injective _).1 (hmP X))
  exact ⟨shrinkS.{w} J _, (ul.{w} J).preimage ((shrinkSIso.{w} J _).hom ≫ A.arrow), shrinkSIso.{w} J _,
    (ul.{w} J).map_preimage _⟩

/-- **`ul J` preserves injective objects.** -/
theorem preservesInjectiveObjects_ul : (ul.{w} J).PreservesInjectiveObjects :=
  UnivExtInj.preservesInjectiveObjects_of_separator.{max v w} (ul.{w} J) (sepSmall J) (isSeparator_ul.{w} J)
    (subobjectsFrom_ul.{w} J _)

/-- **Abelian sheaf `Ext` on a small site does not depend on the universe of the values**: `ul J` induces
`Ext X Y n ≃+ Ext ((ul J).obj X) ((ul J).obj Y) n` (it is `Ext.mapExactFunctor (ul J)`). -/
def extEquivUl (X Y : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    Ext.{v} X Y n ≃+ Ext.{max v w} ((ul.{w} J).obj X) ((ul.{w} J).obj Y) n :=
  UnivExtInj.extEquivOfSeparator.{max v w} (ul.{w} J) (sepSmall J) (isSeparator_ul.{w} J)
    (subobjectsFrom_ul.{w} J _) X Y n

theorem extEquivUl_apply (X Y : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (x : Ext.{v} X Y n) :
    extEquivUl.{w} J X Y n x = x.mapExactFunctor (ul.{w} J) := rfl

end

end UnivSubUlift
