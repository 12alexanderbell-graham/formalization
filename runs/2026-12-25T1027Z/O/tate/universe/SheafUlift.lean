import Closure.UnivSheafCompose

/-!
# Abelian sheaves on a small site, valued in a larger universe (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u2b) of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md`. For a small site
`C : Type v` (`SmallCategory`) Mathlib's instances give sheafification of `AddCommGrpCat.{v}`-valued presheaves but
NOT of `AddCommGrpCat.{max v w}`-valued ones (the plus construction needs the value category's hom universe to equal
the site's), and instance search times out on `J.PreservesSheafification AddCommGrpCat.uliftFunctor` (probe:
`probe_instances.lean`). Here, by explicit terms:

* the size instances of `AddCommGrpCat.{max v w}` at size `v` (`hasLimitsOfSizeShrink` and its relatives);
* **`hasSheafifyBig`**: sheafification of `AddCommGrpCat.{max v w}`-valued presheaves on `(C, J)`, transported from
  `ULiftHom.{max v w} C` along `ULiftHom.equiv` (`Equivalence.hasSheafify`);
* **`preservesSheafificationUlift`**: `AddCommGrpCat.uliftFunctor.{w, v}` commutes with sheafification (Mathlib's
  plus-construction instance, every argument given);
* **`ul J`** `:= sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}`, with `Full`, `Faithful`, `Additive`,
  **`PreservesFiniteLimits`** and **`PreservesFiniteColimits`** (by `UnivSheafCompose`): the change of value universe on
  abelian sheaves is a fully faithful exact functor, as `UnivExtInj.mapExt_bijective_of_separator` needs.
-/

open CategoryTheory Limits GrothendieckTopology

universe w v

namespace UnivSheafUlift

noncomputable section

instance hasLimitsBig : HasLimitsOfSize.{v, v} AddCommGrpCat.{max v w} :=
  hasLimitsOfSizeShrink.{v, v, max v w, max v w} _

instance hasColimitsBig : HasColimitsOfSize.{v, v} AddCommGrpCat.{max v w} :=
  hasColimitsOfSizeShrink.{v, v, max v w, max v w} _

instance preservesLimitsForgetBig : PreservesLimitsOfSize.{v, v} (forget AddCommGrpCat.{max v w}) :=
  preservesLimitsOfSize_shrink.{v, max v w, v, max v w} _

instance preservesFilteredColimitsForgetBig :
    PreservesFilteredColimitsOfSize.{v, v} (forget AddCommGrpCat.{max v w}) :=
  preservesFilteredColimitsOfSize_shrink.{v, max v w, v, max v w} _

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-- The site with hom-sets lifted to `max v w`, with the topology of `J` carried along `ULiftHom.equiv`. -/
abbrev bigTop : GrothendieckTopology (ULiftHom.{max v w} C) :=
  (ULiftHom.equiv : C ≌ ULiftHom.{max v w} C).inverse.inducedTopology J

/-- **Sheafification of `AddCommGrpCat.{max v w}`-valued presheaves on a small site.** -/
instance hasSheafifyBig : HasSheafify J AddCommGrpCat.{max v w} :=
  (ULiftHom.equiv : C ≌ ULiftHom.{max v w} C).hasSheafify J (bigTop.{w} J) AddCommGrpCat.{max v w}

/-- **The universe lift of abelian groups commutes with sheafification.** -/
instance preservesSheafificationUlift : J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v} :=
  @GrothendieckTopology.instPreservesSheafification _ _ J _ _ _ _ AddCommGrpCat.uliftFunctor.{w, v}
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ _ _ => inferInstance) _ _ _ _ _ _ _ _ (fun _ => inferInstance)
    (fun _ => inferInstance) inferInstance inferInstance inferInstance inferInstance

/-- The change of value universe on abelian sheaves. -/
noncomputable abbrev ul : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{max v w} :=
  sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}

example : (ul.{w} J).Full := inferInstance
example : (ul.{w} J).Faithful := inferInstance

instance : (ul.{w} J).Additive where
  map_add := rfl

/-- **`ul J` preserves finite limits.** -/
instance preservesFiniteLimits_ul : PreservesFiniteLimits (ul.{w} J) :=
  UnivSheafCompose.preservesFiniteLimits_sheafCompose J _

/-- **`ul J` preserves finite colimits.** -/
instance preservesFiniteColimits_ul : PreservesFiniteColimits (ul.{w} J) :=
  UnivSheafCompose.preservesFiniteColimits_sheafCompose J _

example : Abelian (Sheaf J AddCommGrpCat.{max v w}) := inferInstance
example : Abelian (Sheaf J AddCommGrpCat.{v}) := inferInstance
example : EnoughInjectives (Sheaf J AddCommGrpCat.{v}) := inferInstance
example : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := inferInstance
/-- The site carried to the small category `AsSmall.{max v w} C`. -/
abbrev smallTop : GrothendieckTopology (AsSmall.{max v w} C) :=
  (AsSmall.equiv : C ≌ AsSmall.{max v w} C).inverse.inducedTopology J

/-- **The category of `AddCommGrpCat.{max v w}`-valued sheaves on a small site is Grothendieck abelian**, through
`AsSmall.{max v w} C` (a `SmallCategory` in `max v w`, where Mathlib's instance applies). -/
instance isGrothendieckAbelianBig : IsGrothendieckAbelian.{max v w} (Sheaf J AddCommGrpCat.{max v w}) :=
  IsGrothendieckAbelian.of_equivalence
    ((AsSmall.equiv : C ≌ AsSmall.{max v w} C).sheafCongr J (smallTop.{w} J) AddCommGrpCat.{max v w}).symm

example : HasExt.{max v w} (Sheaf J AddCommGrpCat.{max v w}) := inferInstance

end

end UnivSheafUlift
