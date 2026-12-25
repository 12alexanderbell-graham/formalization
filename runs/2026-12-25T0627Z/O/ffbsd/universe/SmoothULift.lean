import Closure.FFUnivFiniteTypeULift

/-!
# Smoothness of relative dimension `n` reflects along the universe lift (general tool)

Run 2026-12-25T0627Z, for reader B's `CurveData` at every universe (`runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`,
reader B). Mathlib only.
* `locally_ssrd_of_equiv`: `Locally (IsStandardSmoothOfRelativeDimension n)` moves along ring isomorphisms of source and
  target, across universes (localizations moved by `IsLocalization.ringEquivOfRingEquiv`, Mathlib's cross-universe
  `IsStandardSmoothOfRelativeDimension.comp` and `.equiv`);
* **`smoothOfRelativeDimension_of_lift`**: for `f : X₀ ⟶ Y₀` with `Y₀` affine,
  `SmoothOfRelativeDimension n (schemeLift.map f) → SmoothOfRelativeDimension n f` (the pattern of
  `locallyOfFiniteType_of_lift`: on the affine cover of `X₀` the lift's ring map is `ULift` of the ring map, by `rfl`).
-/

universe w v u u'

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- **`Locally (IsStandardSmoothOfRelativeDimension n)` along ring isomorphisms, across universes.** -/
theorem locally_ssrd_of_equiv (n : ℕ) {R S : Type u} [CommRing R] [CommRing S] {R' S' : Type u'} [CommRing R']
    [CommRing S'] (eR : R ≃+* R') (eS : S' ≃+* S) (g : R' →+* S')
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) g) (f : R →+* S)
    (hf : f = (eS.toRingHom.comp g).comp eR.toRingHom) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f := by
  subst hf
  obtain ⟨s, hs, hloc⟩ := h
  refine ⟨eS '' s, ?_, ?_⟩
  · have : Ideal.map eS.toRingHom (Ideal.span s) = ⊤ := by rw [hs]; exact Ideal.map_top _
    rw [Ideal.map_span] at this
    exact this
  · rintro _ ⟨t, ht, rfl⟩
    have H : (Submonoid.powers t).map eS.toMonoidHom = Submonoid.powers (eS t) := by
      rw [Submonoid.map_powers]; rfl
    have heq : (algebraMap S (Localization.Away (eS t))).comp ((eS.toRingHom.comp g).comp eR.toRingHom) =
        (((IsLocalization.ringEquivOfRingEquiv (Localization.Away t) (Localization.Away (eS t)) eS H).toRingHom.comp
          ((algebraMap S' (Localization.Away t)).comp g)).comp eR.toRingHom) := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
    rw [heq, show n = 0 + (n + 0) by omega]
    exact (RingHom.IsStandardSmoothOfRelativeDimension.equiv _).comp
      ((hloc t ht).comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv eR))

/-- **Smoothness of relative dimension `n` reflects along the lift (affine target).** -/
theorem smoothOfRelativeDimension_of_lift (n : ℕ) {X₀ Y₀ : Scheme.{v}} (f : X₀ ⟶ Y₀) [IsAffine Y₀]
    [SmoothOfRelativeDimension n (schemeLift.{w, v}.map f)] : SmoothOfRelativeDimension n f := by
  rw [HasRingHomProperty.iff_of_source_openCover (P := @SmoothOfRelativeDimension n) X₀.affineCover]
  intro i
  have h : SmoothOfRelativeDimension n (schemeLift.{w, v}.map (X₀.affineCover.f i ≫ f)) := by
    rw [Functor.map_comp, show n = 0 + n by omega]; infer_instance
  have h2 := (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp h
  exact locally_ssrd_of_equiv n ULift.ringEquiv.symm ULift.ringEquiv _ h2 _ rfl

end FFUniv
