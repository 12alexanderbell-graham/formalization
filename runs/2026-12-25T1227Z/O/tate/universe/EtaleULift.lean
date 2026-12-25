import Closure.FFUnivPropULift

/-!
# Étale morphisms along the universe lift of schemes (general tool)

Run 2026-12-25T1227Z, first piece of (u3b) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

* `etale_ulift_iff`: a ring map is étale iff its `ULift` is (across universes);
* `liftOpen U₀`: the open of `schemeLift X₀` over an open `U₀` of `X₀`; `appLE_lift`: on such opens the lift's
  `appLE` is `ULift` of `appLE` (by `rfl`); `isAffineOpen_liftOpen`: it is affine when `U₀` is;
* **`etale_lift_iff`**: `Etale (schemeLift.map f) ↔ Etale f`, for every morphism of schemes.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology FFUniv

namespace UnivEtale

/-- Composition of étale ring maps, across universes. -/
theorem etale_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.comp R S T

/-- **A ring map is étale iff its `ULift` is.** -/
theorem etale_ulift_iff {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    (CommRingCat.uliftFunctor.{w, v}.map φ).hom.Etale ↔ φ.hom.Etale := by
  have e1 : (CommRingCat.uliftFunctor.{w, v}.map φ).hom =
      ((ULift.ringEquiv.{v, w} (R := S)).symm.toRingHom.comp φ.hom).comp
        (ULift.ringEquiv.{v, w} (R := R)).toRingHom := rfl
  have e2 : φ.hom = (((ULift.ringEquiv.{v, w} (R := S)).toRingHom.comp
      (CommRingCat.uliftFunctor.{w, v}.map φ).hom).comp (ULift.ringEquiv.{v, w} (R := R)).symm.toRingHom) := rfl
  constructor
  · intro h
    rw [e2]
    exact etale_comp _ _ (RingHom.Etale.of_bijective ULift.ringEquiv.symm.bijective)
      (etale_comp _ _ h (RingHom.Etale.of_bijective ULift.ringEquiv.bijective))
  · intro h
    rw [e1]
    exact etale_comp _ _ (RingHom.Etale.of_bijective ULift.ringEquiv.bijective)
      (etale_comp _ _ h (RingHom.Etale.of_bijective ULift.ringEquiv.symm.bijective))

/-- The open of the lift over an open of the scheme. -/
noncomputable def liftOpen {X₀ : Scheme.{v}} (U₀ : X₀.Opens) : (schemeLift.{w, v}.obj X₀).Opens :=
  (opensEquiv.{w, v} X₀.carrier).inverse.obj U₀

theorem mem_liftOpen {X₀ : Scheme.{v}} (U₀ : X₀.Opens) (x : schemeLift.{w, v}.obj X₀) :
    x ∈ liftOpen.{w, v} U₀ ↔ homeoLift.{w, v} X₀ x ∈ U₀ := Iff.rfl

/-- **On lifted opens, the lift's `appLE` is `ULift` of `appLE`.** -/
theorem appLE_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) (U₀ : Y₀.Opens) (V₀ : X₀.Opens) (e₀ : V₀ ≤ f ⁻¹ᵁ U₀)
    (e : liftOpen.{w, v} V₀ ≤ schemeLift.{w, v}.map f ⁻¹ᵁ liftOpen.{w, v} U₀) :
    (schemeLift.{w, v}.map f).appLE (liftOpen.{w, v} U₀) (liftOpen.{w, v} V₀) e =
      CommRingCat.uliftFunctor.{w, v}.map (f.appLE U₀ V₀ e₀) := rfl

/-- The lift of a morphism of schemes, on points. -/
theorem lift_base_apply {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) (x : schemeLift.{w, v}.obj X₀) :
    homeoLift.{w, v} Y₀ ((schemeLift.{w, v}.map f).base x) = f.base (homeoLift.{w, v} X₀ x) := rfl

theorem liftOpen_le {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) {U₀ : Y₀.Opens} {V₀ : X₀.Opens} (e₀ : V₀ ≤ f ⁻¹ᵁ U₀) :
    liftOpen.{w, v} V₀ ≤ schemeLift.{w, v}.map f ⁻¹ᵁ liftOpen.{w, v} U₀ :=
  fun _ hx => e₀ hx

/-- **The lift of an open immersion of schemes is an open immersion.** -/
instance isOpenImmersion_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsOpenImmersion f] :
    IsOpenImmersion (schemeLift.{w, v}.map f) :=
  isOpenImmersion_liftHom.{w, v} f.toLRSHom

/-- **The open over an affine open is affine.** -/
theorem isAffineOpen_liftOpen {X₀ : Scheme.{v}} {U₀ : X₀.Opens} (hU : IsAffineOpen U₀) :
    IsAffineOpen (liftOpen.{w, v} U₀) := by
  have : IsAffine U₀.toScheme := hU
  have h := isAffineOpen_opensRange (schemeLift.{w, v}.map U₀.ι)
  have e : (schemeLift.{w, v}.map U₀.ι).opensRange = liftOpen.{w, v} U₀ := by
    ext x
    change x ∈ Set.range (schemeLift.{w, v}.map U₀.ι).base ↔ homeoLift.{w, v} X₀ x ∈ U₀
    constructor
    · rintro ⟨y, rfl⟩
      rw [lift_base_apply]
      exact (U₀.ι_apply _).symm ▸ (homeoLift.{w, v} U₀.toScheme y).2
    · intro hx
      let p : U₀.toScheme := ⟨homeoLift.{w, v} X₀ x, hx⟩
      refine ⟨(homeoLift.{w, v} U₀.toScheme).symm p, ?_⟩
      apply (homeoLift.{w, v} X₀).injective
      rw [lift_base_apply, Homeomorph.apply_symm_apply]
      rfl
  rw [← e]; exact h

/-- `StableUnderCompositionWithLocalizationAwaySource` for étale ring maps. -/
theorem etale_hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale :=
  (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway RingHom.Etale.containsIdentities)).left

/-- **A morphism of schemes is étale iff its universe lift is.** -/
theorem etale_lift_iff {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) :
    Etale (schemeLift.{w, v}.map f) ↔ Etale f := by
  constructor
  · intro h
    constructor
    intro U₀ hU₀ V₀ hV₀ e₀
    have := (schemeLift.{w, v}.map f).etale_appLE (isAffineOpen_liftOpen.{w, v} hU₀)
      (isAffineOpen_liftOpen.{w, v} hV₀) (liftOpen_le.{w, v} f e₀)
    rw [appLE_lift.{w, v} f U₀ V₀ e₀] at this
    exact (etale_ulift_iff.{w, v} _).mp this
  · intro h
    rw [HasRingHomProperty.iff_exists_appLE (P := @Etale) etale_hQ]
    rw [HasRingHomProperty.iff_exists_appLE (P := @Etale) etale_hQ] at h
    intro x
    obtain ⟨U₀, V₀, hx, e₀, hQ⟩ := h (homeoLift.{w, v} X₀ x)
    refine ⟨⟨liftOpen.{w, v} U₀.1, isAffineOpen_liftOpen.{w, v} U₀.2⟩,
      ⟨liftOpen.{w, v} V₀.1, isAffineOpen_liftOpen.{w, v} V₀.2⟩, hx, liftOpen_le.{w, v} f e₀, ?_⟩
    change (CommRingCat.uliftFunctor.{w, v}.map (f.appLE U₀.1 V₀.1 e₀)).hom.Etale
    exact (etale_ulift_iff.{w, v} _).mpr hQ

instance etale_lift {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [Etale f] : Etale (schemeLift.{w, v}.map f) :=
  (etale_lift_iff.{w, v} f).mpr inferInstance

end UnivEtale
