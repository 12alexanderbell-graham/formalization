import Closure.FFUnivBaseULift

/-!
# The universe lift of schemes preserves pullbacks over an affine base (general tool)

Run 2026-12-25T0427Z, piece (v3)(iii) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
* `mem_essImage_iff_small`: a scheme is a universe lift iff its points and its rings of sections are `v`-small;
* `mem_essImage_of_openCover`: a scheme with a `v`-small open cover by affine schemes with `v`-small rings is a lift;
* `mem_essImage_pullback`: a pullback over an affine scheme of two lifts is a lift (the cover of Mathlib's
  `Scheme.Pullback.openCoverOfLeftRight` by the affine covers of the factors; each piece is the spectrum of a tensor
  product of small rings);
* **`preservesLimit_cospan`**: `schemeLift` preserves the pullback of any cospan with affine base, because a fully
  faithful functor whose essential image contains the limit creates it (`createsLimitOfFullyFaithfulOfIso`).
-/

universe w v u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- Points along an isomorphism of schemes. -/
theorem small_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [Small.{v} X] : Small.{v} Y :=
  small_of_surjective (f := e.hom.base) (fun y => ⟨e.inv.base y, by
    change (e.inv ≫ e.hom).base y = y
    rw [e.inv_hom_id]; rfl⟩)

/-- Rings of sections along an isomorphism of schemes. -/
theorem small_sections_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [∀ U : X.Opens, Small.{v} Γ(X, U)]
    (U : Y.Opens) : Small.{v} Γ(Y, U) :=
  small_map (asIso (e.hom.app U)).commRingCatIsoToRingEquiv.toEquiv

/-- The points of a universe lift are small. -/
instance small_schemeLift (X₀ : Scheme.{v}) : Small.{v} (schemeLift.{w, v}.obj X₀) :=
  (inferInstance : Small.{v} (ULift.{w} X₀))

/-- The rings of sections of a universe lift are small. -/
instance small_sections_schemeLift (X₀ : Scheme.{v}) (U : (schemeLift.{w, v}.obj X₀).Opens) :
    Small.{v} Γ(schemeLift.{w, v}.obj X₀, U) :=
  (inferInstance : Small.{v} (ULift.{w} _))

/-- **A scheme is a universe lift iff its points and rings of sections are small.** -/
theorem mem_essImage_iff_small {X : Scheme.{max v w}} :
    schemeLift.{w, v}.essImage X ↔ Small.{v} X ∧ ∀ U : X.Opens, Small.{v} Γ(X, U) := by
  constructor
  · rintro ⟨X₀, ⟨e⟩⟩
    exact ⟨small_of_iso e, small_sections_of_iso e⟩
  · rintro ⟨h1, h2⟩
    exact mem_essImage_schemeLift.{w, v} X

/-- The global sections of the source of an open immersion into a scheme with small sections are small. -/
theorem small_top_of_isOpenImmersion {Z X : Scheme.{u}} (f : Z ⟶ X) [IsOpenImmersion f]
    [∀ U : X.Opens, Small.{v} Γ(X, U)] : Small.{v} Γ(Z, ⊤) :=
  small_map ((f.appIso ⊤).symm.commRingCatIsoToRingEquiv.toEquiv)

/-- **A scheme with a small open cover by affine schemes with small rings is a universe lift.** -/
theorem mem_essImage_of_openCover {X : Scheme.{max v w}} (𝒰 : X.OpenCover) [Small.{v} 𝒰.I₀]
    [∀ i, IsAffine (𝒰.X i)] [∀ i, Small.{v} Γ(𝒰.X i, ⊤)] : schemeLift.{w, v}.essImage X := by
  have : ∀ i, Small.{v} Γ(X, (𝒰.f i).opensRange) := fun i => by
    rw [← Scheme.Hom.image_top_eq_opensRange]
    exact small_map ((𝒰.f i).appIso ⊤).commRingCatIsoToRingEquiv.toEquiv
  exact mem_essImage_of_affineCover.{w, v} (fun i => (𝒰.f i).opensRange)
    (fun i => isAffineOpen_opensRange (𝒰.f i)) 𝒰.iSup_opensRange

/-- **The ring of global sections of a pullback of affine schemes with small rings is small** (it is a tensor
product of the rings). -/
theorem small_top_pullback {U V S : Scheme.{u}} (a : U ⟶ S) (b : V ⟶ S) [IsAffine U] [IsAffine V]
    [IsAffine S] [Small.{v} Γ(U, ⊤)] [Small.{v} Γ(V, ⊤)] : Small.{v} Γ(pullback a b, ⊤) := by
  let e1 : pullback a b ≅ pullback (Spec.map a.appTop) (Spec.map b.appTop) :=
    asIso (pullback.map a b (Spec.map a.appTop) (Spec.map b.appTop) U.isoSpec.hom V.isoSpec.hom
      S.isoSpec.hom (Scheme.isoSpec_hom_naturality a).symm (Scheme.isoSpec_hom_naturality b).symm)
  let _ := a.appTop.hom.toAlgebra
  let _ := b.appTop.hom.toAlgebra
  let e2 := pullbackSpecIso Γ(S, ⊤) Γ(U, ⊤) Γ(V, ⊤)
  have : Small.{v} (TensorProduct Γ(S, ⊤) Γ(U, ⊤) Γ(V, ⊤)) := inferInstance
  have h3 : Small.{v} Γ(Spec (.of (TensorProduct Γ(S, ⊤) Γ(U, ⊤) Γ(V, ⊤))), ⊤) :=
    small_map (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.toEquiv
  exact @small_map _ _ h3 (Scheme.Γ.mapIso (e1 ≪≫ e2).op).symm.commRingCatIsoToRingEquiv.toEquiv

/-- **A pullback over an affine scheme of two universe lifts is a universe lift.** -/
theorem mem_essImage_pullback {X Y S : Scheme.{max v w}} (f : X ⟶ S) (g : Y ⟶ S) [IsAffine S]
    (hX : schemeLift.{w, v}.essImage X) (hY : schemeLift.{w, v}.essImage Y) :
    schemeLift.{w, v}.essImage (pullback f g) := by
  obtain ⟨hX1, hX2⟩ := mem_essImage_iff_small.{w, v}.mp hX
  obtain ⟨hY1, hY2⟩ := mem_essImage_iff_small.{w, v}.mp hY
  let 𝒰 := Scheme.Pullback.openCoverOfLeftRight X.affineCover Y.affineCover f g
  have : Small.{v} 𝒰.I₀ := (inferInstance : Small.{v} (X × Y))
  have : ∀ i, IsAffine (𝒰.X i) := fun i =>
    (inferInstance : IsAffine (pullback (X.affineCover.f i.1 ≫ f) (Y.affineCover.f i.2 ≫ g)))
  have : ∀ i, Small.{v} Γ(𝒰.X i, ⊤) := fun i => by
    have := small_top_of_isOpenImmersion.{v} (X.affineCover.f i.1)
    have := small_top_of_isOpenImmersion.{v} (Y.affineCover.f i.2)
    exact small_top_pullback.{v} (X.affineCover.f i.1 ≫ f) (Y.affineCover.f i.2 ≫ g)
  exact mem_essImage_of_openCover.{w, v} 𝒰

/-- The universe lift of an affine scheme is affine. -/
instance isAffine_schemeLift (S₀ : Scheme.{v}) [IsAffine S₀] : IsAffine (schemeLift.{w, v}.obj S₀) :=
  IsAffine.of_isIso (schemeLift.{w, v}.mapIso S₀.isoSpec ≪≫ schemeSpecIso.{w, v} _).hom

/-- **The universe lift preserves pullbacks over an affine base.** -/
instance preservesLimit_cospan {X₀ Y₀ S₀ : Scheme.{v}} (f : X₀ ⟶ S₀) (g : Y₀ ⟶ S₀) [IsAffine S₀] :
    PreservesLimit (cospan f g) schemeLift.{w, v} := by
  have hP : schemeLift.{w, v}.essImage (pullback (schemeLift.{w, v}.map f) (schemeLift.{w, v}.map g)) :=
    mem_essImage_pullback.{w, v} _ _ (Functor.obj_mem_essImage _ _) (Functor.obj_mem_essImage _ _)
  have hL : schemeLift.{w, v}.essImage (limit (cospan f g ⋙ schemeLift.{w, v})) :=
    Functor.essImage.ofIso (HasLimit.isoOfNatIso (cospanCompIso schemeLift.{w, v} f g)).symm hP
  obtain ⟨P₀, ⟨i⟩⟩ := hL
  have := createsLimitOfFullyFaithfulOfIso P₀ i
  infer_instance

end FFUniv
