import Closure.FFUnivLowerULift

/-!
# Lowering a small scheme to a smaller universe (general tool)

Run 2026-12-25T0227Z, the end of piece (v2) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
A scheme `X : Scheme.{max v w}` whose points and rings of sections are `v`-small is, up to isomorphism, the universe
lift of a scheme in `Scheme.{v}`: `lowerScheme X` and `liftLowerSchemeIso : schemeLift.obj (lowerScheme X) ≅ X`.
-/

universe w v u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

variable {Y Z : LocallyRingedSpace.{v}}

/-- **The lift reflects open immersions.** -/
theorem isOpenImmersion_of_liftHom (g : Y ⟶ Z) (h : LocallyRingedSpace.IsOpenImmersion (liftHom.{w, v} g)) :
    LocallyRingedSpace.IsOpenImmersion g := by
  have hb : IsOpenEmbedding g.base := by
    have e : ⇑g.base = ⇑(Homeomorph.ulift.{w, v} (X := Z)) ∘ ⇑(liftHom.{w, v} g).base ∘
        ⇑(Homeomorph.ulift.{w, v} (X := Y)).symm := rfl
    rw [e]
    exact (Homeomorph.isOpenEmbedding _).comp (h.base_open.comp (Homeomorph.isOpenEmbedding _))
  have : ∀ y, IsIso (g.stalkMap y) := fun y => by
    have hs := stalkMap_liftPHom.{w, v} g.toHom (upPt.{w, v} y)
    have h1 : IsIso ((liftHom.{w, v} g).stalkMap (upPt.{w, v} y)) :=
      LocallyRingedSpace.IsOpenImmersion.stalk_iso _ _
    have h2 : IsIso ((liftPHom.{w, v} g.toHom).stalkMap (upPt.{w, v} y) ≫ (stalkIsoL.{w, v} (upPt.{w, v} y)).hom) :=
      IsIso.comp_isIso' h1 inferInstance
    rw [hs] at h2
    have h3 : IsIso (CommRingCat.uliftFunctor.{w, v}.map (g.toHom.stalkMap y)) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ (stalkIsoL.{w, v} _).hom _ inferInstance h2
    exact @isIso_of_fully_faithful _ _ _ _ CommRingCat.uliftFunctor.{w, v} _ _ _ _ _ h3
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hb

/-- A small ring is the lift of its shrinking. -/
noncomputable def shrinkRingIso (R : CommRingCat.{max v w}) [Small.{v} R] :
    CommRingCat.uliftFunctor.{w, v}.obj (CommRingCat.of (Shrink.{v} R)) ≅ R :=
  (ULift.ringEquiv.{v, w}.trans (Shrink.ringEquiv R)).toCommRingCatIso

theorem iso_inv_hom_base_apply {A B : LocallyRingedSpace.{u}} (e : A ≅ B) (b : B) :
    e.hom.base (e.inv.base b) = b := by
  change (e.inv ≫ e.hom).base b = b
  rw [e.inv_hom_id]; rfl

variable (X : Scheme.{max v w}) [Small.{v} X] [∀ U : X.Opens, Small.{v} Γ(X, U)]

instance : Small.{v} X.toLocallyRingedSpace := (inferInstance : Small.{v} X)

instance : ∀ U : Opens X.toLocallyRingedSpace, Small.{v} (X.toLocallyRingedSpace.presheaf.obj (op U)) :=
  fun U => (inferInstance : Small.{v} Γ(X, U))

/-- **The lowering of a small scheme.** -/
noncomputable def lowerScheme : Scheme.{v} :=
  LocallyRingedSpace.IsOpenImmersion.scheme (lowerLRS.{w, v} X.toLocallyRingedSpace) (fun p => by
    let x : X := (liftLowerIso.{w, v} X.toLocallyRingedSpace).hom.base (upPt.{w, v} p)
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    let R₀ := CommRingCat.of (Shrink.{v} Γ(X, V))
    let iR := shrinkRingIso.{w, v} Γ(X, V)
    let g' : liftLRS.{w, v} (Spec.locallyRingedSpaceObj R₀) ⟶ liftLRS.{w, v} (lowerLRS.{w, v} X.toLocallyRingedSpace) :=
      (specIso.{w, v} R₀).hom ≫ (Spec.toLocallyRingedSpace.mapIso iR.op).inv ≫ hV.fromSpec.toLRSHom ≫
        (liftLowerIso.{w, v} X.toLocallyRingedSpace).inv
    have h1 : LocallyRingedSpace.IsOpenImmersion hV.fromSpec.toLRSHom := inferInstance
    have ha : LocallyRingedSpace.IsOpenImmersion (specIso.{w, v} R₀).hom := inferInstance
    have hb : LocallyRingedSpace.IsOpenImmersion (Spec.toLocallyRingedSpace.mapIso iR.op).inv := inferInstance
    have hd : LocallyRingedSpace.IsOpenImmersion (liftLowerIso.{w, v} X.toLocallyRingedSpace).inv := inferInstance
    have hcd := @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ hV.fromSpec.toLRSHom h1 _ hd
    have hbcd := @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ _ hb _ hcd
    have h2 : LocallyRingedSpace.IsOpenImmersion g' := @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ _ ha _ hbcd
    let g := preHom.{w, v} g'
    have hg : LocallyRingedSpace.IsOpenImmersion g := isOpenImmersion_of_liftHom.{w, v} g h2
    refine ⟨R₀, g, ?_, hg⟩
    obtain ⟨z, hz⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hxV
    let w := (specIso.{w, v} R₀).inv.base ((Spec.toLocallyRingedSpace.mapIso iR.op).hom.base z)
    have hw : g'.base w = upPt.{w, v} p := by
      let a := (specIso.{w, v} R₀).hom
      let b := (Spec.toLocallyRingedSpace.mapIso iR.op).inv
      let c := hV.fromSpec.toLRSHom
      let d := (liftLowerIso.{w, v} X.toLocallyRingedSpace).inv
      let y0 := (Spec.toLocallyRingedSpace.mapIso iR.op).hom.base z
      have e1 : a.base w = y0 := iso_inv_hom_base_apply _ _
      have e2 : b.base y0 = z := iso_hom_inv_base_apply _ _
      have e3 : d.base x = upPt.{w, v} p := iso_hom_inv_base_apply _ _
      have e4 : c.base z = x := hz
      calc g'.base w = d.base (c.base (b.base (a.base w))) := rfl
        _ = d.base (c.base (b.base y0)) := congrArg (fun t => d.base (c.base (b.base t))) e1
        _ = d.base (c.base z) := congrArg (fun t => d.base (c.base t)) e2
        _ = d.base x := congrArg (fun t => d.base t) e4
        _ = upPt.{w, v} p := e3
    exact ⟨downPt w, congrArg downPt hw⟩)

/-- **A small scheme is the universe lift of its lowering.** -/
noncomputable def liftLowerSchemeIso : schemeLift.{w, v}.obj (lowerScheme.{w, v} X) ≅ X :=
  Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso (liftLowerIso.{w, v} X.toLocallyRingedSpace)

/-- **Small schemes are in the essential image of the universe lift.** -/
theorem mem_essImage_schemeLift : schemeLift.{w, v}.essImage X :=
  ⟨lowerScheme.{w, v} X, ⟨liftLowerSchemeIso.{w, v} X⟩⟩

end FFUniv
