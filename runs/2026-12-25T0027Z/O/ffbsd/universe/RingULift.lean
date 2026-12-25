import Mathlib

/-!
# A universe lift functor for commutative rings, preserving limits and filtered colimits (general tool)

Run 2026-12-25T0027Z, first piece of option (a) of (v2) in `../UNIVERSE_ROUTE.md`: Mathlib at the pin has
`TopCat.uliftFunctor` and `CommAlgCat.uliftFunctor` but no universe lift of `CommRingCat`, which a universe lift of
`Scheme` needs for its structure sheaf (sheaf condition: limits; stalks: filtered colimits). Mathlib only.

* `CommRingCat.uliftFunctor : CommRingCat.{v} ⥤ CommRingCat.{max v w}` (`R ↦ ULift R`), fully faithful;
* `uliftCompForget : uliftFunctor ⋙ forget ≅ forget ⋙ CategoryTheory.uliftFunctor`;
* `preservesLimitsOfShape_uliftFunctor`: it preserves limits of every shape `J` with `[SmallCategory J]` in universe
  `v` (the shapes of sheaf conditions on a `v`-space), and `preservesColimitsOfShape_uliftFunctor` filtered colimits
  of such shapes (stalks);
* the lift of a local ring is local; `isSheaf_comp_uliftFunctor`: a sheaf of rings on a `v`-space stays a sheaf
  after lifting its values.
-/

universe w v

open CategoryTheory Limits

namespace CommRingCat

/-- **The universe lift functor of commutative rings.** -/
def uliftFunctor : CommRingCat.{v} ⥤ CommRingCat.{max v w} where
  obj R := CommRingCat.of (ULift.{w} R)
  map {R S} f := CommRingCat.ofHom <|
    (ULift.ringEquiv.{v, w} (R := S)).symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)

/-- The universe lift of commutative rings is fully faithful. -/
def fullyFaithfulUliftFunctor : (uliftFunctor.{w, v}).FullyFaithful where
  preimage {R S} f := CommRingCat.ofHom <|
    (ULift.ringEquiv.{v, w} (R := S)).toRingHom.comp (f.hom.comp (ULift.ringEquiv.{v, w} (R := R)).symm.toRingHom)

instance : (uliftFunctor.{w, v}).Full := fullyFaithfulUliftFunctor.full

instance : (uliftFunctor.{w, v}).Faithful := fullyFaithfulUliftFunctor.faithful

/-- On underlying types the lift is `ULift`. -/
def uliftCompForget :
    uliftFunctor.{w, v} ⋙ forget CommRingCat.{max v w} ≅ forget CommRingCat.{v} ⋙ CategoryTheory.uliftFunctor.{w, v} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)

variable (J : Type v) [SmallCategory J]

instance preservesLimitsOfShape_uliftFunctor : PreservesLimitsOfShape J uliftFunctor.{w, v} := by
  have : PreservesLimitsOfShape J (uliftFunctor.{w, v} ⋙ forget CommRingCat.{max v w}) :=
    preservesLimitsOfShape_of_natIso uliftCompForget.symm
  have : HasLimitsOfShape J CommRingCat.{max v w} := inferInstance
  have : PreservesLimitsOfShape J (forget CommRingCat.{max v w}) := inferInstance
  have : ReflectsLimitsOfShape J (forget CommRingCat.{max v w}) := reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat.{max v w})

instance preservesColimitsOfShape_uliftFunctor [IsFiltered J] :
    PreservesColimitsOfShape J uliftFunctor.{w, v} := by
  have : PreservesColimitsOfShape J (uliftFunctor.{w, v} ⋙ forget CommRingCat.{max v w}) :=
    preservesColimitsOfShape_of_natIso uliftCompForget.symm
  have : IsFiltered (AsSmall.{max v w} J) := IsFiltered.of_equivalence AsSmall.equiv
  have : HasColimitsOfShape (AsSmall.{max v w} J) CommRingCat.{max v w} := inferInstance
  have : HasColimitsOfShape J CommRingCat.{max v w} := hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  have : PreservesFilteredColimitsOfSize.{v, v} (forget CommRingCat.{max v w}) :=
    preservesFilteredColimitsOfSize_shrink _
  have : PreservesColimitsOfShape J (forget CommRingCat.{max v w}) := inferInstance
  have : ReflectsColimitsOfShape J (forget CommRingCat.{max v w}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat.{max v w})

/-- A local ring lifts to a local ring. -/
instance (R : CommRingCat.{v}) [IsLocalRing R] : IsLocalRing (uliftFunctor.{w, v}.obj R) := by
  change IsLocalRing (ULift.{w} R)
  have : Nontrivial (ULift.{w} R) := inferInstance
  exact IsLocalRing.of_surjective' (ULift.ringEquiv.{v, w} (R := R)).symm.toRingHom
    (ULift.ringEquiv.{v, w} (R := R)).symm.surjective

instance preservesLimitsOfSize_uliftFunctor : PreservesLimitsOfSize.{v, v} uliftFunctor.{w, v} :=
  ⟨fun {J} _ => preservesLimitsOfShape_uliftFunctor J⟩

/-- **A sheaf of rings on a `v`-space stays a sheaf after lifting its values** (the sheaf-condition half of a
universe lift of locally ringed spaces). -/
theorem isSheaf_comp_uliftFunctor (X : TopCat.{v}) (F : TopCat.Presheaf CommRingCat.{v} X) (h : F.IsSheaf) :
    TopCat.Presheaf.IsSheaf (F ⋙ uliftFunctor.{w, v}) :=
  Presheaf.isSheaf_comp_of_isSheaf _ F _ h

end CommRingCat
