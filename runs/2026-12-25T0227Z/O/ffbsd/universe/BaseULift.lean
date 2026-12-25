import Closure.FFUnivSmallScheme

/-!
# Lowering a proper scheme over a small affine base, with its structure map (general tool)

Run 2026-12-25T0227Z, the first step of piece (v3) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
* `specLiftIso e`: for a ring isomorphism `e : R₀ ≃+* R` from `R₀ : Type v`, `Spec R ≅ schemeLift.obj (Spec R₀)`;
* `mem_essImage_of_isProper`: a scheme proper over `Spec R`, `R` small, is a universe lift;
* `lowerOver`: a scheme over `schemeLift.obj S₀` in the essential image is the lift of a scheme over `S₀`, with the
  structure map lowered by full faithfulness.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- **`Spec R ≅ schemeLift.obj (Spec R₀)` along a ring isomorphism `R₀ ≃+* R`.** -/
noncomputable def specLiftIso {R₀ : Type v} {R : Type (max v w)} [CommRing R₀] [CommRing R] (e : R₀ ≃+* R) :
    Spec (CommRingCat.of R) ≅ schemeLift.{w, v}.obj (Spec (CommRingCat.of R₀)) :=
  Scheme.Spec.mapIso ((ULift.ringEquiv.{v, w} (R := R₀)).trans e).toCommRingCatIso.op ≪≫
    (schemeSpecIso.{w, v} (CommRingCat.of R₀)).symm

/-- **A scheme proper over `Spec R`, `R` small, is a universe lift.** -/
theorem mem_essImage_of_isProper {X : Scheme.{max v w}} {R : CommRingCat.{max v w}} [Small.{v} R]
    (f : X ⟶ Spec R) [IsProper f] : schemeLift.{w, v}.essImage X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact mem_essImage_of_finiteType.{w, v} f

/-- **A scheme over a lifted base, in the essential image, is the lift of a scheme over the base**, with the
structure map lowered by full faithfulness. -/
theorem lowerOver {X : Scheme.{max v w}} {S₀ : Scheme.{v}} (f : X ⟶ schemeLift.{w, v}.obj S₀)
    (hX : schemeLift.{w, v}.essImage X) :
    ∃ (X₀ : Scheme.{v}) (f₀ : X₀ ⟶ S₀) (e : schemeLift.{w, v}.obj X₀ ≅ X), schemeLift.{w, v}.map f₀ = e.hom ≫ f := by
  obtain ⟨X₀, ⟨e⟩⟩ := hX
  exact ⟨X₀, fullyFaithfulSchemeLift.{w, v}.preimage (e.hom ≫ f), e, fullyFaithfulSchemeLift.{w, v}.map_preimage _⟩

end FFUniv
