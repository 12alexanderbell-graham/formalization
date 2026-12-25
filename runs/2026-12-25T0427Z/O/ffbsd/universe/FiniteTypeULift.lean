import Closure.FFUnivPropULift

/-!
# Local finite type reflects along the universe lift (general tool)

Run 2026-12-25T0427Z, piece (v3)(iv) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
* `isOpenImmersion_schemeLift_map`: the lift of an open immersion is an open immersion;
* **`locallyOfFiniteType_of_lift`**: for `f : X₀ ⟶ Y₀` with `Y₀` affine, `LocallyOfFiniteType (schemeLift.map f) →
  LocallyOfFiniteType f` (on the affine cover of `X₀`, the ring map of the lift is `ULift` of the ring map, by `rfl`).
  Over a field, local Noetherianity then follows by Mathlib's `LocallyOfFiniteType.isLocallyNoetherian`.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- **The lift of an open immersion of schemes is an open immersion.** -/
instance isOpenImmersion_schemeLift_map {X₀ Y₀ : Scheme.{v}} (g : X₀ ⟶ Y₀) [IsOpenImmersion g] :
    IsOpenImmersion (schemeLift.{w, v}.map g) :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (liftHom.{w, v} g.toLRSHom))

/-- **Local finite type reflects along the lift (affine target).** -/
theorem locallyOfFiniteType_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [LocallyOfFiniteType (schemeLift.{w, v}.map f)] : LocallyOfFiniteType f := by
  rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) X₀.affineCover]
  intro i
  have h : LocallyOfFiniteType (schemeLift.{w, v}.map (X₀.affineCover.f i ≫ f)) := by
    rw [Functor.map_comp]; infer_instance
  have h2 := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp h
  have e : ((X₀.affineCover.f i ≫ f).appTop).hom = ULift.ringEquiv.toRingHom.comp
      (((schemeLift.{w, v}.map (X₀.affineCover.f i ≫ f)).appTop).hom.comp ULift.ringEquiv.symm.toRingHom) := rfl
  rw [e]
  exact (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.surjective).comp
    (h2.comp (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.symm.surjective))

end FFUniv
