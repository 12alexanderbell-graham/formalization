import Closure.UnivEtLift

/-!
# Base change of étale schemes commutes with the universe lift (general tool)

Run 2026-12-25T1627Z, piece (u4), pullback part. Mathlib only. `L := schemeLift.{w, v}`.

* `mem_essImage_of_isOpenImmersion`, `mem_essImage_of_cover` (a scheme with a small open cover by lifts is a lift),
  **`mem_essImage_pullback'`** (a pullback of lifts over a lift is a lift, ANY base: FFUniv's `mem_essImage_pullback`
  needed an affine base), so **`preservesLimit_cospan'`**: `L` preserves every pullback;
* **`bcLift g`**: `liftEt Z₀ ⋙ (base change along L.map g) ≅ (base change along g) ⋙ liftEt Y₀`, for every
  `g : Y₀ ⟶ Z₀` (reader B's `baseChange`, written with Mathlib's `MorphismProperty.Over.pullback`);
* `liftEtU`, `siteMapU`: the same on reader B's sites with lifted hom-sets (`SheafHTransport.EtU`), and
  **`siteLift g`**: `liftEtU Z₀ ⋙ siteMapU (L.map g) ≅ siteMapU g ⋙ liftEtU Y₀` (`siteMapU g` is reader B's
  `siteMap g` by `rfl`, checked in the test file).
-/

universe w v u t s

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivBaseLift

noncomputable section

/-! ## The lift preserves all pullbacks -/

/-- An open subscheme of a lift is a lift. -/
theorem mem_essImage_of_isOpenImmersion {Z X : Scheme.{max v w}} (f : Z ⟶ X) [IsOpenImmersion f]
    (hX : schemeLift.{w, v}.essImage X) : schemeLift.{w, v}.essImage Z := by
  obtain ⟨h1, h2⟩ := mem_essImage_iff_small.{w, v}.mp hX
  refine mem_essImage_iff_small.{w, v}.mpr ⟨small_of_injective f.isOpenEmbedding.injective, fun U => ?_⟩
  exact small_map ((f.appIso U).symm.commRingCatIsoToRingEquiv.toEquiv)

/-- **A scheme with a small open cover by lifts is a lift.** -/
theorem mem_essImage_of_cover {P : Scheme.{max v w}} (𝒰 : P.OpenCover) [Small.{v} 𝒰.I₀]
    (h : ∀ i, schemeLift.{w, v}.essImage (𝒰.X i)) : schemeLift.{w, v}.essImage P := by
  have hs : ∀ i, Small.{v} (𝒰.X i) := fun i => ((mem_essImage_iff_small.{w, v}).mp (h i)).1
  have : Small.{v} P := by
    refine small_of_surjective (f := fun p : (Σ i, 𝒰.X i) => (𝒰.f p.1) p.2) ?_
    intro p
    obtain ⟨q, hq⟩ := 𝒰.covers p
    exact ⟨⟨𝒰.idx p, q⟩, hq⟩
  let ι := {V : P.affineOpens // Small.{v} Γ(P, V.1)}
  have : Small.{v} ι := small_of_injective (f := fun V : ι => (V.1.1 : Set P))
    (fun a b hab => Subtype.ext (Subtype.ext (SetLike.coe_injective hab)))
  have : ∀ V : ι, Small.{v} Γ(P, V.1.1) := fun V => V.2
  refine mem_essImage_of_affineCover.{w, v} (fun V : ι => V.1.1) (fun V => V.1.2) ?_
  refine top_unique fun p _ => ?_
  obtain ⟨q, hq⟩ := 𝒰.covers p
  obtain ⟨W, hW, hqW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := q) trivial
  have h2 := ((mem_essImage_iff_small.{w, v}).mp (h (𝒰.idx p))).2
  have hsW : Small.{v} Γ(P, (𝒰.f (𝒰.idx p)) ''ᵁ W) :=
    small_map ((𝒰.f (𝒰.idx p)).appIso W).commRingCatIsoToRingEquiv.toEquiv
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨⟨_, hW.image_of_isOpenImmersion (𝒰.f (𝒰.idx p))⟩, hsW⟩, ⟨q, hqW, hq⟩⟩

/-- **A pullback of two lifts over a lift is a lift** (any base). -/
theorem mem_essImage_pullback' {X Y S : Scheme.{max v w}} (f : X ⟶ S) (g : Y ⟶ S)
    (hX : schemeLift.{w, v}.essImage X) (hY : schemeLift.{w, v}.essImage Y) (hS : schemeLift.{w, v}.essImage S) :
    schemeLift.{w, v}.essImage (pullback f g) := by
  have : Small.{v} S := ((mem_essImage_iff_small.{w, v}).mp hS).1
  let 𝒰 := Scheme.Pullback.openCoverOfBase S.affineCover f g
  have : Small.{v} 𝒰.I₀ := (inferInstance : Small.{v} S)
  refine mem_essImage_of_cover.{w, v} 𝒰 fun i => ?_
  exact mem_essImage_pullback.{w, v} (pullback.snd f (S.affineCover.f i)) (pullback.snd g (S.affineCover.f i))
    (mem_essImage_of_isOpenImmersion.{w, v} (pullback.fst f (S.affineCover.f i)) hX)
    (mem_essImage_of_isOpenImmersion.{w, v} (pullback.fst g (S.affineCover.f i)) hY)

/-- **The universe lift preserves every pullback.** -/
instance preservesLimit_cospan' {X₀ Y₀ S₀ : Scheme.{v}} (f : X₀ ⟶ S₀) (g : Y₀ ⟶ S₀) :
    PreservesLimit (cospan f g) schemeLift.{w, v} := by
  have hP : schemeLift.{w, v}.essImage (pullback (schemeLift.{w, v}.map f) (schemeLift.{w, v}.map g)) :=
    mem_essImage_pullback'.{w, v} _ _ (Functor.obj_mem_essImage _ _) (Functor.obj_mem_essImage _ _)
      (Functor.obj_mem_essImage _ _)
  have hL : schemeLift.{w, v}.essImage (limit (cospan f g ⋙ schemeLift.{w, v})) :=
    Functor.essImage.ofIso (HasLimit.isoOfNatIso (cospanCompIso schemeLift.{w, v} f g)).symm hP
  obtain ⟨P₀, ⟨i⟩⟩ := hL
  have := createsLimitOfFullyFaithfulOfIso P₀ i
  infer_instance

/-! ## Base change of étale schemes -/

section BaseChange

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- Reader B's base change of étale schemes (`ReaderTateB.baseChange`). -/
abbrev bc {Y Z : Scheme.{u}} (g : Y ⟶ Z) : Z.Etale ⥤ Y.Etale := MorphismProperty.Over.pullback @Etale.{u} ⊤ g

/-- The naturality square of `bcLift`, over plain schemes (no étale types: `rw` there fails, see PROMPT notes). -/
theorem bcLift_nat {A B S T : Scheme.{v}} (a : A ⟶ S) (b : B ⟶ S) (h : T ⟶ S) (fl : A ⟶ B) (hw : fl ≫ b = a) :
    pullback.lift (pullback.fst (schemeLift.{w, v}.map a) (schemeLift.{w, v}.map h) ≫ schemeLift.{w, v}.map fl)
        (pullback.snd (schemeLift.{w, v}.map a) (schemeLift.{w, v}.map h))
        (by rw [Category.assoc, ← Functor.map_comp, hw, pullback.condition]) ≫
      (PreservesPullback.iso schemeLift.{w, v} b h).inv =
    (PreservesPullback.iso schemeLift.{w, v} a h).inv ≫
      schemeLift.{w, v}.map (pullback.lift (pullback.fst a h ≫ fl) (pullback.snd a h)
        (by rw [Category.assoc, hw, pullback.condition])) := by
  rw [Iso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    simp only [Category.assoc, PreservesPullback.iso_hom_fst]
    rw [← Functor.map_comp, pullback.lift_fst, Functor.map_comp, ← Category.assoc, PreservesPullback.iso_inv_fst]
  · rw [pullback.lift_snd]
    simp only [Category.assoc, PreservesPullback.iso_hom_snd]
    rw [← Functor.map_comp, pullback.lift_snd, PreservesPullback.iso_inv_snd]

/-- **Base change commutes with the universe lift.** -/
def bcLift : UnivEtLift.liftEt.{w, v} Z₀ ⋙ bc (schemeLift.{w, v}.map g) ≅ bc g ⋙ UnivEtLift.liftEt.{w, v} Y₀ :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (PreservesPullback.iso schemeLift.{w, v} U.hom g).symm (by
      change (PreservesPullback.iso schemeLift.{w, v} U.hom g).inv ≫ schemeLift.{w, v}.map (pullback.snd U.hom g) =
        pullback.snd (schemeLift.{w, v}.map U.hom) (schemeLift.{w, v}.map g)
      exact PreservesPullback.iso_inv_snd _ _ _))
    (fun {U V} f => by
      refine MorphismProperty.Over.Hom.ext ?_
      exact bcLift_nat.{w, v} U.hom V.hom g f.left (MorphismProperty.Over.w f))

end BaseChange

/-! ## The same on reader B's sites -/

/-- `liftEt` on reader B's sites (hom-sets lifted). -/
abbrev liftEtU (Y₀ : Scheme.{v}) : SheafHTransport.EtU Y₀ ⥤ SheafHTransport.EtU (schemeLift.{w, v}.obj Y₀) :=
  ULiftHom.equiv.inverse ⋙ UnivEtLift.liftEt.{w, v} Y₀ ⋙ ULiftHom.equiv.functor

/-- Reader B's `siteMap g`. -/
abbrev siteMapU {Y Z : Scheme.{u}} (g : Y ⟶ Z) : SheafHTransport.EtU Z ⥤ SheafHTransport.EtU Y :=
  ULiftHom.equiv.inverse ⋙ bc g ⋙ ULiftHom.equiv.functor

/-- **`siteMap` commutes with the universe lift.** -/
def siteLift {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀) :
    liftEtU.{w, v} Z₀ ⋙ siteMapU (schemeLift.{w, v}.map g) ≅ siteMapU g ⋙ liftEtU.{w, v} Y₀ :=
  Functor.isoWhiskerLeft ULiftHom.equiv.inverse (Functor.isoWhiskerRight (bcLift.{w, v} g) ULiftHom.equiv.functor)

end

end UnivBaseLift
