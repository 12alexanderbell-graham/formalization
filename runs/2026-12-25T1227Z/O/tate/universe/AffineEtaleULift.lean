import Closure.UnivEtaleULift

/-!
# The small affine étale site along the universe lift (general tool)

Run 2026-12-25T1227Z, piece (u3b) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.
For `Y₀ : Scheme.{v}`, Mathlib's small affine étale site `Y₀.AffineEtale` (rings `R` with an étale
`Spec R ⟶ Y₀`) and that of the lift `schemeLift.obj Y₀ : Scheme.{max v w}`:

* `specIsoNat`: `schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R` (the statement of `FFUniv.SpecNat`'s
  `schemeSpecIso_naturality`, re-proved here because that module imports OpenAI's library);
* `liftAE Y₀ : Y₀.AffineEtale ⥤ (schemeLift.obj Y₀).AffineEtale`, `R ↦ ULift R`, faithful and full;
* `mem_essImage_of_lft`: a quasi-compact scheme locally of finite type over a universe lift is a universe lift
  (the pattern of `FFUniv.mem_essImage_of_finiteType`, over any lifted base), so the ring of every object of the
  lift's affine étale site is small (`small_left`) and `liftAE` is essentially surjective;
* **`equivAE Y₀ : Y₀.AffineEtale ≌ (schemeLift.obj Y₀).AffineEtale`**.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology FFUniv

namespace UnivAffineEtale

theorem specComp_nat {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R =
      specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
  have hn : liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec =
      (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) :=
    identityToΓSpec.naturality (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ))
  have hr : (globalIso.{w, v} R).hom ≫
      LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op =
      CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom := by
    ext r
    apply ULift.ext
    exact (congrArg (fun f => f.hom r.down) (Spec_Γ_naturality φ)).symm
  calc liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R
      = (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec) ≫
          Spec.locallyRingedSpaceMap (globalIso.{w, v} R).hom := (Category.assoc _ _ _).symm
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap ((globalIso.{w, v} R).hom ≫
          LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) := by
        rw [hn, Category.assoc, Spec.locallyRingedSpaceMap_comp]
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom) := by rw [hr]
    _ = specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
        rw [Spec.locallyRingedSpaceMap_comp, ← Category.assoc]; rfl

/-- **`schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R`.** -/
theorem specIsoNat {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    schemeLift.{w, v}.map (Spec.map φ) ≫ (schemeSpecIso.{w, v} R).hom =
      (schemeSpecIso.{w, v} S).hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) :=
  Scheme.Hom.ext' (specComp_nat.{w, v} φ)

theorem specIsoNat' {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) ≫ (schemeSpecIso.{w, v} R).inv =
      (schemeSpecIso.{w, v} S).inv ≫ schemeLift.{w, v}.map (Spec.map φ) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← specIsoNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (Y₀ : Scheme.{v})

/-- The lift of an object of the affine étale site. -/
noncomputable def liftObj (X : Y₀.AffineEtale) : (schemeLift.{w, v}.obj Y₀).AffineEtale :=
  haveI : Etale X.hom := X.prop
  Scheme.AffineEtale.mk (R := CommRingCat.uliftFunctor.{w, v}.obj X.left.unop)
    ((schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom)

theorem liftObj_hom (X : Y₀.AffineEtale) :
    (liftObj.{w, v} Y₀ X).hom = (schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom := rfl

/-- **The affine étale site of `Y₀` into that of its lift.** -/
noncomputable def liftAE : Y₀.AffineEtale ⥤ (schemeLift.{w, v}.obj Y₀).AffineEtale where
  obj := liftObj.{w, v} Y₀
  map {X Y} f := MorphismProperty.CostructuredArrow.homMk
    (CommRingCat.uliftFunctor.{w, v}.map f.left.unop).op trivial (by
      change Spec.map (CommRingCat.uliftFunctor.{w, v}.map f.left.unop) ≫
        (schemeSpecIso.{w, v} Y.left.unop).inv ≫ schemeLift.{w, v}.map Y.hom =
        (schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom
      rw [← Category.assoc, specIsoNat', Category.assoc, ← Functor.map_comp]
      congr 2
      exact f.w)
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful_liftAE : (liftAE.{w, v} Y₀).Faithful where
  map_injective {X Y} f g h := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    have h' : CommRingCat.uliftFunctor.{w, v}.map f.left.unop = CommRingCat.uliftFunctor.{w, v}.map g.left.unop :=
      congrArg (fun k => k.left.unop) h
    exact Quiver.Hom.unop_inj (CommRingCat.uliftFunctor.{w, v}.map_injective h')

instance full_liftAE : (liftAE.{w, v} Y₀).Full where
  map_surjective {X Y} h := by
    let g := CommRingCat.fullyFaithfulUliftFunctor.{w, v}.preimage h.left.unop
    have hg : CommRingCat.uliftFunctor.{w, v}.map g = h.left.unop :=
      CommRingCat.fullyFaithfulUliftFunctor.{w, v}.map_preimage _
    refine ⟨MorphismProperty.CostructuredArrow.homMk g.op trivial ?_, ?_⟩
    · change Spec.map g ≫ Y.hom = X.hom
      apply schemeLift.{w, v}.map_injective
      have hw : Spec.map h.left.unop ≫ (schemeSpecIso.{w, v} Y.left.unop).inv ≫ schemeLift.{w, v}.map Y.hom =
          (schemeSpecIso.{w, v} X.left.unop).inv ≫ schemeLift.{w, v}.map X.hom := h.w
      rw [← hg] at hw
      have hw' := (Category.assoc _ _ _).trans hw
      have hw'' := (congrArg (· ≫ schemeLift.{w, v}.map Y.hom) (specIsoNat'.{w, v} g).symm).trans hw'
      rw [Functor.map_comp]
      exact (cancel_epi (schemeSpecIso.{w, v} X.left.unop).inv).mp ((Category.assoc _ _ _).symm.trans hw'')
    · apply MorphismProperty.CostructuredArrow.Hom.ext
      change (CommRingCat.uliftFunctor.{w, v}.map g).op = h.left
      rw [hg]; rfl

/-- **A quasi-compact scheme locally of finite type over a universe lift is a universe lift.** -/
theorem mem_essImage_of_lft {X : Scheme.{max v w}} (f : X ⟶ schemeLift.{w, v}.obj Y₀) [LocallyOfFiniteType f]
    [CompactSpace X] : schemeLift.{w, v}.essImage X := by
  let ι := {p : X.affineOpens × (schemeLift.{w, v}.obj Y₀).affineOpens // p.1.1 ≤ f ⁻¹ᵁ p.2.1}
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : ι => (V.1.1.1 : Set X))
    (fun V => V.1.1.1.isOpen) (fun x _ => by
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f.base x) trivial
      obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ W) (x := x) hxW
      exact Set.mem_iUnion.mpr ⟨⟨(⟨V, hV⟩, ⟨W, hW⟩), hVW⟩, hxV⟩)
  have hsm : ∀ V : t, Small.{v} Γ(X, V.1.1.1.1) := fun V =>
    small_of_finiteType _ (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance
      V.1.1.2 V.1.1.1 V.1.2)
  refine mem_essImage_of_affineCover.{w, v} (ι := t) (fun V => V.1.1.1.1) (fun V => V.1.1.1.2) ?_
  refine top_unique (fun x _ => ?_)
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hx
  obtain ⟨V, hV, hxV⟩ := hx
  exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩

/-- The ring of an object of the lift's affine étale site is small. -/
theorem small_left (Z : (schemeLift.{w, v}.obj Y₀).AffineEtale) : Small.{v} Z.left.unop := by
  have : Etale Z.hom := Z.prop
  have h := mem_essImage_of_lft.{w, v} Y₀ Z.hom
  have hs := ((mem_essImage_iff_small.{w, v}).mp h).2 ⊤
  exact @small_map _ _ hs (Scheme.ΓSpecIso Z.left.unop).symm.commRingCatIsoToRingEquiv.toEquiv

/-- **Every object of the lift's affine étale site is the lift of one of `Y₀`'s.** -/
instance essSurj_liftAE : (liftAE.{w, v} Y₀).EssSurj where
  mem_essImage Z := by
    have : Etale Z.hom := Z.prop
    have := small_left.{w, v} Y₀ Z
    let R := Z.left.unop
    let e : Shrink.{v} R ≃+* R := Shrink.ringEquiv R
    let i : CommRingCat.uliftFunctor.{w, v}.obj (CommRingCat.of (Shrink.{v} R)) ≅ R :=
      ((ULift.ringEquiv.{v, w} (R := Shrink.{v} R)).trans e).toCommRingCatIso
    let g : schemeLift.{w, v}.obj (Spec (CommRingCat.of (Shrink.{v} R))) ⟶ schemeLift.{w, v}.obj Y₀ :=
      (specLiftIso.{w, v} e).inv ≫ Z.hom
    let f₀ := fullyFaithfulSchemeLift.{w, v}.preimage g
    have hf₀ : schemeLift.{w, v}.map f₀ = g := fullyFaithfulSchemeLift.{w, v}.map_preimage g
    have : Etale f₀ := (UnivEtale.etale_lift_iff.{w, v} f₀).mp (by rw [hf₀]; infer_instance)
    refine ⟨Scheme.AffineEtale.mk f₀, ⟨MorphismProperty.CostructuredArrow.isoMk i.symm.op trivial trivial ?_⟩⟩
    change Spec.map i.inv ≫ Z.hom = (schemeSpecIso.{w, v} _).inv ≫ schemeLift.{w, v}.map f₀
    rw [hf₀]
    change Spec.map i.inv ≫ Z.hom = (schemeSpecIso.{w, v} _).inv ≫
      ((schemeSpecIso.{w, v} _).hom ≫ Spec.map i.inv) ≫ Z.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

instance isEquivalence_liftAE : (liftAE.{w, v} Y₀).IsEquivalence where

/-- **The affine étale sites of `Y₀` and of its universe lift are equivalent.** -/
noncomputable def equivAE : Y₀.AffineEtale ≌ (schemeLift.{w, v}.obj Y₀).AffineEtale :=
  (liftAE.{w, v} Y₀).asEquivalence

end UnivAffineEtale
