import Closure.FFUnivFiniteTypeULift

/-!
# Closed immersions, separatedness and properness reflect along the universe lift (general tool)

Run 2026-12-25T0427Z, piece (v3)(iv) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
* **`isClosedImmersion_of_lift`**: the base map is a closed embedding through the homeomorphism `homeoLift`, and the
  stalk maps are surjective because the lift's stalk maps are their `ULift`s (`stalkMap_liftPHom`);
* **`isSeparated_of_lift`** (affine target): the lift of the diagonal is the diagonal of the lift up to the
  comparison isomorphism (`preservesLimit_cospan`);
* **`isProper_of_lift`** (affine target): with `universallyClosed_of_lift` and `locallyOfFiniteType_of_lift`.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- **Closed immersions reflect along the lift.** -/
theorem isClosedImmersion_of_lift {X₀ Y₀ : Scheme.{v}} (g : X₀ ⟶ Y₀)
    [IsClosedImmersion (schemeLift.{w, v}.map g)] : IsClosedImmersion g := by
  have hb : IsClosedEmbedding g.base := by
    have e : ⇑g.base = homeoLift.{w, v} Y₀ ∘ (schemeLift.{w, v}.map g).base ∘ (homeoLift.{w, v} X₀).symm := by
      rw [lift_base_eq]; funext x; simp
    rw [e]
    exact (homeoLift.{w, v} Y₀).isClosedEmbedding.comp
      ((schemeLift.{w, v}.map g).isClosedEmbedding.comp (homeoLift.{w, v} X₀).symm.isClosedEmbedding)
  have hs : ∀ x, Function.Surjective (g.stalkMap x) := fun x => by
    let y : schemeLift.{w, v}.obj X₀ := (homeoLift.{w, v} X₀).symm x
    have h := stalkMap_liftPHom.{w, v} (Y := X₀.toLocallyRingedSpace) g.toHom y
    have h1 : Function.Surjective ((schemeLift.{w, v}.map g).stalkMap y) :=
      (schemeLift.{w, v}.map g).stalkMap_surjective y
    have h2 : Function.Surjective (CommRingCat.uliftFunctor.{w, v}.map (g.toHom.stalkMap x)).hom := by
      have : CommRingCat.uliftFunctor.{w, v}.map (g.toHom.stalkMap x) =
          (stalkIsoL.{w, v} (Y := Y₀.toLocallyRingedSpace) ((liftPHom.{w, v} g.toHom).base y)).inv ≫
            (liftPHom.{w, v} g.toHom).stalkMap y ≫ (stalkIsoL.{w, v} (Y := X₀.toLocallyRingedSpace) y).hom := by
        rw [h, Iso.inv_hom_id_assoc]; rfl
      rw [this]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp]
      exact ((ConcreteCategory.bijective_of_isIso (stalkIsoL.{w, v} (Y := X₀.toLocallyRingedSpace) y).hom).2.comp
        h1).comp (ConcreteCategory.bijective_of_isIso (stalkIsoL.{w, v} (Y := Y₀.toLocallyRingedSpace) _).inv).2
    intro b
    obtain ⟨a, ha⟩ := h2 (ULift.up b)
    exact ⟨a.down, congrArg ULift.down ha⟩
  exact { stalkMap_surjective := hs, isClosedEmbedding := hb }

/-- **Separatedness reflects along the lift (affine target).** -/
theorem isSeparated_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [IsSeparated (schemeLift.{w, v}.map f)] : IsSeparated f := by
  have hc : schemeLift.{w, v}.map (pullback.diagonal f) ≫ pullbackComparison schemeLift.{w, v} f f =
      pullback.diagonal (schemeLift.{w, v}.map f) := by
    apply pullback.hom_ext <;> simp [← Functor.map_comp]
  have h1 : IsClosedImmersion (schemeLift.{w, v}.map (pullback.diagonal f) ≫
      pullbackComparison schemeLift.{w, v} f f) := by
    rw [hc]; infer_instance
  have : IsClosedImmersion (schemeLift.{w, v}.map (pullback.diagonal f)) :=
    (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).mp h1
  exact ⟨isClosedImmersion_of_lift.{w, v} _⟩

/-- **Properness reflects along the lift (affine target).** -/
theorem isProper_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [IsProper (schemeLift.{w, v}.map f)] : IsProper f where
  toIsSeparated := isSeparated_of_lift.{w, v} f
  toUniversallyClosed := universallyClosed_of_lift.{w, v} f
  toLocallyOfFiniteType := locallyOfFiniteType_of_lift.{w, v} f

end FFUniv
