import Closure.FFUnivPullbackULift

/-!
# Properties reflected by the universe lift of schemes (general tool)

Run 2026-12-25T0427Z, piece (v3)(iv) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only. For
`f : X₀ ⟶ Y₀` in `Scheme.{v}` with `Y₀` affine (the case of a scheme over a field):
* `homeoLift X₀ : schemeLift.obj X₀ ≃ₜ X₀` and `(schemeLift.map f).base = homeoLift⁻¹ ∘ f.base ∘ homeoLift`;
* **`universallyClosed_of_lift`**: `UniversallyClosed (schemeLift.map f) → UniversallyClosed f` (every base change
  of `f` lifts to a base change of the lift, `preservesLimit_cospan`, and closed maps reflect along the homeomorphism);
* **`isIntegral_of_lift`**: a scheme whose lift is integral is integral (irreducible through the homeomorphism,
  reduced stalk by stalk through `stalkIsoL`);
* **`geometricallyIntegral_of_lift`**: `GeometricallyIntegral (schemeLift.map f) → GeometricallyIntegral f` (a fibre
  over `Spec K` lifts to a fibre over `Spec (ULift K)`).
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- The underlying space of the lift is `ULift` of the space. -/
def homeoLift (X₀ : Scheme.{v}) : schemeLift.{w, v}.obj X₀ ≃ₜ X₀ :=
  (Homeomorph.ulift : ULift.{w} X₀ ≃ₜ X₀)

theorem lift_base_eq {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) :
    ⇑(schemeLift.{w, v}.map f).base = (homeoLift.{w, v} Y₀).symm ∘ f.base ∘ homeoLift.{w, v} X₀ := rfl

theorem isClosedMap_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) (h : IsClosedMap (schemeLift.{w, v}.map f).base) :
    IsClosedMap f.base := by
  have e : ⇑f.base = homeoLift.{w, v} Y₀ ∘ (schemeLift.{w, v}.map f).base ∘ (homeoLift.{w, v} X₀).symm := by
    rw [lift_base_eq]; funext x; simp
  rw [e]
  exact (homeoLift.{w, v} Y₀).isClosedMap.comp (h.comp (homeoLift.{w, v} X₀).symm.isClosedMap)

/-- **Universal closedness reflects along the lift (affine target).** -/
theorem universallyClosed_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [UniversallyClosed (schemeLift.{w, v}.map f)] : UniversallyClosed f := by
  constructor
  intro X' Y' i₁ i₂ f' h
  exact isClosedMap_of_lift f'
    (UniversallyClosed.universally_isClosedMap (f := schemeLift.{w, v}.map f) _ _ _ (h.map schemeLift.{w, v}))

/-- **A scheme whose lift is integral is integral.** -/
theorem isIntegral_of_lift (X₀ : Scheme.{v}) [IsIntegral (schemeLift.{w, v}.obj X₀)] : IsIntegral X₀ := by
  obtain ⟨h1, h2⟩ :=
    (isIntegral_iff_irreducibleSpace_and_isReduced (X := schemeLift.{w, v}.obj X₀)).mp inferInstance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨(homeoLift.{w, v} X₀).surjective.irreducibleSpace (homeoLift.{w, v} X₀).continuous, ?_⟩
  suffices H : ∀ x : X₀, _root_.IsReduced (X₀.presheaf.stalk x) from isReduced_of_isReduced_stalk X₀
  intro x
  let y : schemeLift.{w, v}.obj X₀ := (homeoLift.{w, v} X₀).symm x
  have : _root_.IsReduced ((liftLRS.{w, v} X₀.toLocallyRingedSpace).presheaf.stalk y) :=
    isReduced_stalk_of_isReduced (schemeLift.{w, v}.obj X₀) y
  let g : X₀.presheaf.stalk x →+* (schemeLift.{w, v}.obj X₀).presheaf.stalk y :=
    (stalkIsoL.{w, v} (Y := X₀.toLocallyRingedSpace) y).inv.hom.comp ULift.ringEquiv.symm.toRingHom
  exact isReduced_of_injective g
    ((ConcreteCategory.bijective_of_isIso (stalkIsoL.{w, v} (Y := X₀.toLocallyRingedSpace) y).inv).1.comp
      ULift.ringEquiv.symm.injective)

/-- **Geometric integrality reflects along the lift (affine target).** -/
theorem geometricallyIntegral_of_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [GeometricallyIntegral (schemeLift.{w, v}.map f)] : GeometricallyIntegral f := by
  constructor
  intro K _ y Z fst snd h
  let i := schemeSpecIso.{w, v} (CommRingCat.of K)
  have h'' : IsPullback (schemeLift.{w, v}.map fst) (schemeLift.{w, v}.map snd ≫ i.hom) (schemeLift.{w, v}.map f)
      (i.inv ≫ schemeLift.{w, v}.map y) :=
    (h.map schemeLift.{w, v}).of_iso (Iso.refl _) (Iso.refl _) i (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have : IsIntegral (schemeLift.{w, v}.obj Z) :=
    GeometricallyIntegral.geometrically_isIntegral (f := schemeLift.{w, v}.map f) (K := ULift.{w} K)
      (i.inv ≫ schemeLift.{w, v}.map y) _ _ h''
  exact isIntegral_of_lift.{w, v} Z

end FFUniv
