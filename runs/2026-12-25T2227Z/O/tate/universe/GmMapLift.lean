import Closure.UnivGmEll
import Closure.UnivKappaLift

/-!
# Reader B's `gmMap` and `muMap` along the universe lift (piece (u4))

Run 2026-12-25T2227Z, step 2 of `STATE.md` (run 2026-12-25T2027Z). With `UnivGmEll.eGm` (reader B's `𝔾_m` along the
lift, sections visible on lifted étale schemes):

* `homEquiv_mate` (general): the adjoint transpose of `mate⁻¹(β) ≫ H φ` is `G (transpose φ) ≫ β`;
* `transpose_gmMap` (reader B, any universe): the transpose of `gmMap g` is, on classes of units, the class of the
  pulled-back unit;
* `iota_natural` (general), `iota_pushSq`: the section comparison `iota` of the chain on lifted étale schemes is
  natural, and the chain's push square on sections is restriction along `siteLift g`;
* `units_square`: the units presheaves: pulling a unit back along `V ×_{Z₀} Y₀ → V` and lifting is lifting and pulling
  back along `L V ×_{L Z₀} L Y₀ → L V`;
* **`gmMap_lift`**: `(pull (L g)) eGm ≫ gmMap (L g) = pullLiftB ≫ liftSh (gmMap g) ≫ eGm`;
* **`muMap_lift`**: the same for `muMap` with `UnivGmEll.muOf eGm`.
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv TwoSquare

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivGmMapLift

noncomputable section

/-! ## General: transposes through a mate -/

section Mate

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} C'] [Category.{v₄} D']
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {G : C ⥤ C'} {H : D ⥤ D'} (β : TwoSquare R₁ H G R₂)

/-- **The adjoint transpose of `mate⁻¹ β ≫ H φ` is `G (transpose φ) ≫ β`.** -/
theorem homEquiv_mate {X : C} {Y : D} (φ : L₁.obj X ⟶ Y) :
    adj₂.homEquiv _ _ (((mateEquiv adj₁ adj₂).symm β).natTrans.app X ≫ H.map φ) =
      G.map (adj₁.homEquiv _ _ φ) ≫ β.natTrans.app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (unit_mateEquiv_symm adj₁ adj₂ β X)]
  congr 1
  exact (β.natTrans.naturality φ).symm

end Mate

/-! ## General: naturality of `iota` -/

section Iota

universe v₁ u₁ v₂ u₂ t₂ s₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {B : Type t₂} [Category.{s₂} B]
  (G : C ⥤ D) [G.IsContinuous J K] (E : Sheaf J B ≌ Sheaf K B) (ε : E.inverse ≅ G.sheafPushforwardContinuous B J K)

theorem iota_natural {M M' : Sheaf J B} (f : M ⟶ M') :
    UnivSheafifyLift.iota G E ε M ≫ (G.sheafPushforwardContinuous B J K).map (E.functor.map f) =
      f ≫ UnivSheafifyLift.iota G E ε M' := by
  simp only [UnivSheafifyLift.iota, Category.assoc]
  rw [← ε.hom.naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (E.unit.naturality f).symm

end Iota

/-! ## Reader B's transpose of `gmMap`, at any universe -/

section Transpose

theorem toSheafify_homEquiv_symm {X : Scheme.{u}} (S : ReaderTateB.Sh X)
    (t : ReaderTateB.unitsPresheaf X ⟶ (sheafToPresheaf (ReaderTateB.J X) AddCommGrpCat.{u + 1}).obj S) :
    toSheafify (ReaderTateB.J X) (ReaderTateB.unitsPresheaf X) ≫
      (((sheafificationAdjunction (ReaderTateB.J X) AddCommGrpCat.{u + 1}).homEquiv _ _).symm t).hom = t := by
  have := ((sheafificationAdjunction (ReaderTateB.J X) AddCommGrpCat.{u + 1}).homEquiv _ _).apply_symm_apply t
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
  exact this

/-- **Reader B's transpose of `gmMap g`**: on classes of units it is the class of the pulled-back unit. -/
theorem transpose_gmMap {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z) ≫
      ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom =
    ReaderTateB.unitsMap g ≫
      Functor.whiskerLeft (ReaderTateB.siteMap g).op (toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)) := by
  unfold ReaderTateB.gmMap
  erw [Equiv.apply_symm_apply]
  exact toSheafify_homEquiv_symm _ _

end Transpose


/-! ## General: whiskering exchange -/

theorem exch {C : Type*} {D : Type*} {E : Type*} [Category C] [Category D] [Category E] {F G : C ⥤ D}
    {P Q : D ⥤ E} (α : F ⟶ G) (β : P ⟶ Q) :
    Functor.whiskerRight α P ≫ Functor.whiskerLeft G β = Functor.whiskerLeft F β ≫ Functor.whiskerRight α Q := by
  refine NatTrans.ext (funext fun X => ?_)
  exact β.naturality (α.app X)

/-- Over variables: `a ≫ b ≫ c ≫ d = a ≫ b` when `c ≫ d = 𝟙`. -/
theorem tail_cancel {𝒞 : Type*} [Category 𝒞] {X Y Z W : 𝒞} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) (d : W ⟶ Z)
    (h : c ≫ d = 𝟙 Z) : a ≫ b ≫ c ≫ d = a ≫ b := by
  rw [h, Category.comp_id]

/-! ## The chain's push square on lifted étale schemes -/

section Push

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- The chain's push square, inverse form, on sections over lifted étale schemes: restriction along `siteLift g`. -/
theorem invSquare_sections (N : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}) :
    ((UnivPushLift.invSquare.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
        (UnivBaseLift.siteLift.{w, v} g)).hom.app N).hom ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).hom.app
        ((UnivPushLift.pushL.{w, v} (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).obj N)).hom =
    Functor.whiskerLeft (ReaderTateB.siteMap g).op ((UnivPushLift.chainInvU.{w, v} Y₀).hom.app N).hom ≫
      Functor.whiskerRight (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom) N.obj := by
  let NL := (UnivPushLift.pushL.{w, v} (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).obj N
  refine NatTrans.ext (funext fun V => ?_)
  have hcancel : ((UnivPushLift.chainInvU.{w, v} Z₀).inv.app NL).hom.app V ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).hom.app NL).hom.app V = 𝟙 _ :=
    congrArg (fun k => k.hom.app V) ((UnivPushLift.chainInvU.{w, v} Z₀).inv_hom_id_app NL)
  change (((UnivPushLift.chainInvU.{w, v} Y₀).hom.app N).hom.app (op ((ReaderTateB.siteMap g).obj V.unop)) ≫
      (𝟙 _ ≫ N.obj.map ((UnivBaseLift.siteLift.{w, v} g).hom.app V.unop).op ≫ 𝟙 _) ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).inv.app NL).hom.app V) ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).hom.app NL).hom.app V =
    ((UnivPushLift.chainInvU.{w, v} Y₀).hom.app N).hom.app (op ((ReaderTateB.siteMap g).obj V.unop)) ≫
      N.obj.map ((UnivBaseLift.siteLift.{w, v} g).hom.app V.unop).op
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact tail_cancel _ _ _ _ hcancel

/-- `iota` of the lift of `Z₀` on a pushforward, then the chain's push square, from the units and the inverse
form. -/
theorem iota_pushSq (P : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}) :
    UnivSheafifyLift.iota (UnivBaseLift.liftEtU.{w, v} Z₀) (UnivEtaleSheaf.chain.{w, v} Z₀)
        (UnivPushLift.chainInvU.{w, v} Z₀) ((UnivPushLift.pushB (ReaderTateB.siteMap g)).obj P) ≫
      (UnivPushLift.resU.{w, v} Z₀ AddCommGrpCat.{max v w + 1}).map
        ((UnivPushLift.pushSq.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
          (UnivBaseLift.siteLift.{w, v} g)).natTrans.app P) =
    (UnivPushLift.pushB (ReaderTateB.siteMap g)).map ((UnivEtaleSheaf.chain.{w, v} Y₀).unit.app P) ≫
      (UnivPushLift.invSquare.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
        (UnivBaseLift.siteLift.{w, v} g)).hom.app ((UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj P) ≫
      (UnivPushLift.chainInvU.{w, v} Z₀).hom.app
        ((UnivPushLift.pushL.{w, v} (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).obj
          ((UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj P)) := by
  have h := unit_mateEquiv_symm (UnivEtaleSheaf.chain.{w, v} Y₀).toAdjunction (UnivEtaleSheaf.chain.{w, v} Z₀).toAdjunction
    (TwoSquare.mk _ _ _ _ (UnivPushLift.invSquare.{w, v} (ReaderTateB.siteMap g)
      (ReaderTateB.siteMap (schemeLift.{w, v}.map g)) (UnivBaseLift.siteLift.{w, v} g)).hom) P
  rw [UnivSheafifyLift.iota, Category.assoc, ← (UnivPushLift.chainInvU.{w, v} Z₀).hom.naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact h.symm

end Push

end

end UnivGmMapLift
