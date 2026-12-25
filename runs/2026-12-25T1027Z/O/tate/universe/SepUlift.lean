import Closure.UnivSheafUlift

/-!
# The separator of abelian sheaves in a larger universe comes from the smaller one (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u2c), first half, of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md`. For a small site
`C : Type v`:

* `freeYonedaUliftIso`: `Presheaf.freeYoneda X (ULift ℤ) ≅ Presheaf.freeYoneda X ℤ ⋙ uliftFunctor` (componentwise
  `sigmaComparison`; the universe lift preserves coproducts);
* `sheafFreeYonedaIso`: `Sheaf.freeYoneda J X (ULift ℤ) ≅ (ul J).obj (Sheaf.freeYoneda J X ℤ)` (sheafification commutes
  with the universe lift: `sheafComposeNatIso`);
* `sepSmall J := ∐_X Sheaf.freeYoneda J X ℤ` and **`isSeparator_ul`**: `(ul J).obj (sepSmall J)` is a separator of
  `Sheaf J AddCommGrpCat.{max v w}` (Mathlib's `Sheaf.isSeparator` in the large category, moved along `ul J`, which
  preserves coproducts).
-/

open CategoryTheory Limits GrothendieckTopology Opposite UnivSheafUlift

universe w v

namespace UnivSepUlift

noncomputable section

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-- The universe lift of abelian groups. -/
abbrev UL : AddCommGrpCat.{v} ⥤ AddCommGrpCat.{max v w} := AddCommGrpCat.uliftFunctor.{w, v}

instance (I : Type v) : PreservesColimitsOfShape (Discrete I) UL.{w} :=
  (inferInstance : PreservesColimitsOfSize.{v, v} UL.{w}).preservesColimitsOfShape

/-- `freeYoneda` commutes with the universe lift of abelian groups. -/
def freeYonedaUliftIso (X : C) (M : AddCommGrpCat.{v}) :
    Presheaf.freeYoneda X (UL.{w}.obj M) ≅ Presheaf.freeYoneda X M ⋙ UL.{w} :=
  NatIso.ofComponents (fun Y => (PreservesCoproduct.iso UL.{w} (fun (_ : (yoneda.obj X).obj Y) => M)).symm) (by
    intro Y Y' f
    refine Sigma.hom_ext _ _ (fun i => ?_)
    simp only [Iso.symm_hom, PreservesCoproduct.inv_hom, Functor.comp_map, Presheaf.freeYoneda]
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
      ← Functor.map_comp, Sigma.ι_comp_map', Category.id_comp])

/-- A separator is carried along an isomorphism. -/
lemma isSeparator_of_iso {D : Type*} [Category* D] {G G' : D} (e : G ≅ G') (h : IsSeparator G) :
    IsSeparator G' := by
  refine (isSeparator_def _).2 fun X Y f g hfg => h.def f g fun k => ?_
  have := hfg (e.inv ≫ k)
  simpa using e.hom ≫= this

/-- The abelian group `ULift ℤ` of universe `v`. -/
abbrev intV : AddCommGrpCat.{v} := AddCommGrpCat.of (ULift.{v} ℤ)

/-- **Its universe lift separates `AddCommGrpCat.{max v w}`.** -/
lemma isSeparator_ul_int : IsSeparator (UL.{w}.obj intV.{v}) := by
  refine (isSeparator_def _).2 fun A B f g h => ?_
  ext x
  have := congrArg (fun φ => φ (ULift.up (ULift.up 1)))
    (congrArg AddCommGrpCat.Hom.hom (h (AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (fun y => y.down.down • x)
        (fun y z => by simp [add_smul])))))
  change f.hom ((1 : ℤ) • x) = g.hom ((1 : ℤ) • x) at this
  simpa using this

/-- Sheafified `freeYoneda` commutes with the universe lift. -/
def sheafFreeYonedaIso (X : C) (M : AddCommGrpCat.{v}) :
    Sheaf.freeYoneda J X (UL.{w}.obj M) ≅ (ul.{w} J).obj (Sheaf.freeYoneda J X M) :=
  (presheafToSheaf J _).mapIso (freeYonedaUliftIso.{w} X M) ≪≫
    (sheafComposeNatIso J UL.{w} (sheafificationAdjunction J _) (sheafificationAdjunction J _)).app
      (Presheaf.freeYoneda X M)

instance hasCoproductsSmall : HasColimitsOfSize.{v, v} (Sheaf J AddCommGrpCat.{v}) :=
  IsGrothendieckAbelian.hasColimits.{v} _

instance hasCoproductsBig : HasColimitsOfSize.{v, v} (Sheaf J AddCommGrpCat.{max v w}) := by
  have : HasColimitsOfSize.{max v w, max v w} (Sheaf J AddCommGrpCat.{max v w}) :=
    IsGrothendieckAbelian.hasColimits.{max v w} _
  exact hasColimitsOfSizeShrink.{v, v, max v w, max v w} _

instance (K : Type v) : HasColimitsOfShape (Discrete K) (Sheaf J AddCommGrpCat.{v}) :=
  (hasCoproductsSmall J).has_colimits_of_shape _

instance (K : Type v) : HasColimitsOfShape (Discrete K) (Sheaf J AddCommGrpCat.{max v w}) :=
  (hasCoproductsBig.{w} J).has_colimits_of_shape _

/-- The separator of the small category: `∐_X freeYoneda J X (ULift ℤ)`. -/
abbrev sepSmall : Sheaf J AddCommGrpCat.{v} :=
  ∐ (fun (p : C × Unit) => Sheaf.freeYoneda J p.1 intV.{v})

instance (K : Type v) : PreservesColimitsOfShape (Discrete K) (ul.{w} J) :=
  UnivSheafCompose.preservesColimitsOfShape_sheafCompose J _ _

/-- **`(ul J).obj (sepSmall J)` is a separator of `Sheaf J AddCommGrpCat.{max v w}`.** -/
theorem isSeparator_ul : IsSeparator ((ul.{w} J).obj (sepSmall J)) := by
  have hS : ObjectProperty.IsSeparating (.ofObj (fun (_ : Unit) => UL.{w}.obj intV.{v})) :=
    fun X Y f g h => isSeparator_ul_int.{w, v}.def f g fun k => h _ (ObjectProperty.ofObj_apply _ ()) k
  have hbig := Sheaf.isSeparator J hS
  refine isSeparator_of_iso ?_ hbig
  exact (Sigma.mapIso (fun p => sheafFreeYonedaIso.{w} J p.1 intV.{v})) ≪≫
    (PreservesCoproduct.iso (ul.{w} J) (fun (p : C × Unit) => Sheaf.freeYoneda J p.1 intV.{v})).symm

end

end UnivSepUlift
