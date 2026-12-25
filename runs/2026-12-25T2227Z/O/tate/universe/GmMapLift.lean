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


/-! ## General: a kernel square from the square of the ambient objects -/

section KernelSquare

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {CZ : Type u₁} {CY : Type u₂} {DZ : Type u₃} {DY : Type u₄} [Category.{v₁} CZ] [Category.{v₂} CY]
  [Category.{v₃} DZ] [Category.{v₄} DY] {P : CZ ⥤ CY} {PL : DZ ⥤ DY} {LZ : CZ ⥤ DZ} {LY : CY ⥤ DY}

/-- Over variables: if the ambient maps commute with the lift (`hG`), so do the maps of subobjects. -/
theorem kernel_square (a : LZ ⋙ PL ⟶ P ⋙ LY) {M G : CZ} {M' G' : CY} {m γ : DZ} {m' γ' : DY}
    {ιZ : M ⟶ G} {ιY : M' ⟶ G'} {ιLZ : m ⟶ γ} {ιLY : m' ⟶ γ'} (hm : Mono ιLY)
    {mu : P.obj M ⟶ M'} {gm : P.obj G ⟶ G'} {muL : PL.obj m ⟶ m'} {gmL : PL.obj γ ⟶ γ'}
    {eZ : LZ.obj G ⟶ γ} {eY : LY.obj G' ⟶ γ'} {muZ : LZ.obj M ⟶ m} {muY : LY.obj M' ⟶ m'}
    (h1 : mu ≫ ιY = P.map ιZ ≫ gm) (h2 : muL ≫ ιLY = PL.map ιLZ ≫ gmL)
    (h3 : muZ ≫ ιLZ = LZ.map ιZ ≫ eZ) (h4 : muY ≫ ιLY = LY.map ιY ≫ eY)
    (hG : PL.map eZ ≫ gmL = a.app G ≫ LY.map gm ≫ eY) :
    PL.map muZ ≫ muL = a.app M ≫ LY.map mu ≫ muY := by
  refine (cancel_mono ιLY).1 ?_
  have hn := a.naturality ιZ
  simp only [Functor.comp_map] at hn
  rw [Category.assoc, h2, ← Category.assoc, ← Functor.map_comp, h3, Functor.map_comp, Category.assoc, hG,
    ← Category.assoc, hn, Category.assoc, Category.assoc, Category.assoc, h4, ← Category.assoc (LY.map mu),
    ← Functor.map_comp, h1, Functor.map_comp, Category.assoc]

end KernelSquare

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


/-! ## The units presheaves along base change and the lift -/

section Units

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- **Pulling a unit back along `V ×_{Z₀} Y₀ → V`, then lifting, is lifting, then pulling back along
`L V ×_{L Z₀} L Y₀ → L V`** (read through `siteLift g`). -/
theorem units_square :
    Functor.whiskerRight (ReaderTateB.unitsMap g) AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≫
      Functor.whiskerLeft (ReaderTateB.siteMap g).op (UnivGmEll.theta.{w, v} Y₀).hom ≫
      Functor.whiskerRight (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom)
        (UnivGmLift.unitsPresheaf (schemeLift.{w, v}.obj Y₀)) =
    (UnivGmEll.theta.{w, v} Z₀).hom ≫
      Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀).op (ReaderTateB.unitsMap (schemeLift.{w, v}.map g)) := by
  refine NatTrans.ext (funext fun V => ?_)
  ext x
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  have h2 := PreservesPullback.iso_inv_fst schemeLift.{w, v} (ULiftHom.equiv.inverse.obj V.unop).hom g
  have h3 := congrArg Scheme.Hom.appTop h2
  rw [Scheme.Hom.comp_appTop] at h3
  exact ConcreteCategory.congr_hom h3 (ULift.up.{w} (Additive.toMul x.down.down).val)

end Units

/-! ## `gmMap` along the lift -/

section GmMap

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- `iota` on a pushforward, then the chain's push square: restriction along `siteLift g` of `iota`. -/
theorem iota_pushSq_hom (P : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}) :
    (UnivSheafifyLift.iota (UnivBaseLift.liftEtU.{w, v} Z₀) (UnivEtaleSheaf.chain.{w, v} Z₀)
        (UnivPushLift.chainInvU.{w, v} Z₀) ((UnivPushLift.pushB (ReaderTateB.siteMap g)).obj P)).hom ≫
      Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀).op
        ((UnivPushLift.pushSq.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
          (UnivBaseLift.siteLift.{w, v} g)).natTrans.app P).hom =
    Functor.whiskerLeft (ReaderTateB.siteMap g).op
        (UnivSheafifyLift.iota (UnivBaseLift.liftEtU.{w, v} Y₀) (UnivEtaleSheaf.chain.{w, v} Y₀)
          (UnivPushLift.chainInvU.{w, v} Y₀) P).hom ≫
      Functor.whiskerRight (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom)
        ((UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj P).obj := by
  have h := congrArg (fun k => k.hom) (iota_pushSq.{w, v} g P)
  have h2 := invSquare_sections.{w, v} g ((UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj P)
  exact h.trans ((congrArg (fun k => Functor.whiskerLeft (ReaderTateB.siteMap g).op
    ((UnivEtaleSheaf.chain.{w, v} Y₀).unit.app P).hom ≫ k) h2).trans (Category.assoc _ _ _).symm)

/-- **The transpose of `gmMap` along the lift**: `eGm` then the transpose of `gmMap (L g)` is the lift of the
transpose of `gmMap g`, then the push square, then `eGm`. -/
theorem transpose_lift :
    (UnivGmEll.eGm.{w, v} Z₀).hom ≫ (ReaderTateB.adj (schemeLift.{w, v}.map g)).homEquiv _ _
        (ReaderTateB.gmMap (schemeLift.{w, v}.map g)) =
    (UnivEtaleSheaf.liftSh.{w, v} Z₀).map ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)) ≫
      (UnivKappaLift.pushSqB.{w, v} g).natTrans.app (ReaderTateB.Gm Y₀) ≫
      (ReaderTateB.push (schemeLift.{w, v}.map g)).map (UnivGmEll.eGm.{w, v} Y₀).hom := by
  haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Z₀)
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Z₀
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀))
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Z₀)
  refine UnivSheafifyLift.ext_lift (UnivBaseLift.liftEtU.{w, v} Z₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
    (UnivEtaleSheaf.chain.{w, v} Z₀) (UnivPushLift.chainInvU.{w, v} Z₀) (UnivGmLift.unitsPresheaf Z₀) _ _ ?_
  have e1Z := UnivGmEll.eGm_fac.{w, v} Z₀
  have e2L := transpose_gmMap (schemeLift.{w, v}.map g)
  have L1 := ((reassoc_of% e1Z) (Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀).op
      ((ReaderTateB.adj (schemeLift.{w, v}.map g)).homEquiv _ _ (ReaderTateB.gmMap (schemeLift.{w, v}.map g))).hom)).trans
    (congrArg (fun k => (UnivGmEll.theta.{w, v} Z₀).hom ≫ Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀).op k) e2L)
  refine L1.trans ?_
  have hN := iota_natural (UnivBaseLift.liftEtU.{w, v} Z₀) (UnivEtaleSheaf.chain.{w, v} Z₀)
    (UnivPushLift.chainInvU.{w, v} Z₀) ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Z₀)).map
      ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)))
  have hN' := congrArg (fun k => k.hom) hN
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hN'
  have hP := UnivKappaLift.pushSqB_app.{w, v} g (ReaderTateB.Gm Y₀)
  have hS := iota_pushSq_hom.{w, v} g ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj (ReaderTateB.Gm Y₀))
  have hX := exch (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom) (UnivGmEll.eGm.{w, v} Y₀).hom.hom
  have e2 := transpose_gmMap g
  have e1Y := UnivGmEll.eGm_fac.{w, v} Y₀
  have hX2 := exch (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom)
    (toSheafify (ReaderTateB.J (schemeLift.{w, v}.obj Y₀)) (ReaderTateB.unitsPresheaf (schemeLift.{w, v}.obj Y₀)))
  have us := units_square.{w, v} g
  have hW := ((Functor.whiskerRight_comp (toSheafify (SheafHTransport.JU Z₀) (UnivGmLift.unitsPresheaf Z₀))
      ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom AddCommGrpCat.uliftFunctor.{w + 1, v + 1}).symm.trans
    (congrArg (fun k => Functor.whiskerRight k AddCommGrpCat.uliftFunctor.{w + 1, v + 1}) e2)).trans
    (Functor.whiskerRight_comp _ _ AddCommGrpCat.uliftFunctor.{w + 1, v + 1})
  rw [hP]
  have R := (congrArg (fun k => UnivSheafifyLift.wr (SheafHTransport.JU Z₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
      (UnivGmLift.unitsPresheaf Z₀) ≫ k) ((reassoc_of% hN') (Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀).op
        ((UnivPushLift.pushSq.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
          (UnivBaseLift.siteLift.{w, v} g)).natTrans.app
            ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj (ReaderTateB.Gm Y₀))).hom ≫
        Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀ ⋙ UnivBaseLift.siteMapU (schemeLift.{w, v}.map g)).op
          (UnivGmEll.eGm.{w, v} Y₀).hom.hom))).trans <|
    (congrArg (fun k => UnivSheafifyLift.wr (SheafHTransport.JU Z₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
      (UnivGmLift.unitsPresheaf Z₀) ≫ ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Z₀)).map
          ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g))).hom ≫ k)
      ((reassoc_of% hS) (Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Z₀ ⋙
        UnivBaseLift.siteMapU (schemeLift.{w, v}.map g)).op (UnivGmEll.eGm.{w, v} Y₀).hom.hom))).trans <|
    (congrArg (fun k => UnivSheafifyLift.wr (SheafHTransport.JU Z₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
      (UnivGmLift.unitsPresheaf Z₀) ≫ ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Z₀)).map
          ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g))).hom ≫
        Functor.whiskerLeft (ReaderTateB.siteMap g).op
          (UnivSheafifyLift.iota (UnivBaseLift.liftEtU.{w, v} Y₀) (UnivEtaleSheaf.chain.{w, v} Y₀)
            (UnivPushLift.chainInvU.{w, v} Y₀)
              ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj (ReaderTateB.Gm Y₀))).hom ≫ k) hX).trans <|
    ((reassoc_of% hW) _).trans <|
    (congrArg (fun k => Functor.whiskerRight (ReaderTateB.unitsMap g) AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≫
      Functor.whiskerLeft (ReaderTateB.siteMap g).op k ≫
        Functor.whiskerRight (NatTrans.op (UnivBaseLift.siteLift.{w, v} g).hom)
          (UnivGmLift.Gm (schemeLift.{w, v}.obj Y₀)).obj) e1Y).trans <|
    (congrArg (fun k => Functor.whiskerRight (ReaderTateB.unitsMap g) AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≫
      Functor.whiskerLeft (ReaderTateB.siteMap g).op (UnivGmEll.theta.{w, v} Y₀).hom ≫ k) hX2.symm).trans <|
    (reassoc_of% us) _
  exact R.symm

/-- **Reader B's `gmMap` along the universe lift**: `(L g)^*` of `eGm`, then `gmMap (L g)`, is `pullLiftB`, then the
lift of `gmMap g`, then `eGm`. -/
theorem gmMap_lift :
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).map (UnivGmEll.eGm.{w, v} Z₀).hom ≫
        ReaderTateB.gmMap (schemeLift.{w, v}.map g) =
      (UnivPullHLift.pullLiftB.{w, v} g).hom.app (ReaderTateB.Gm Z₀) ≫
        (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.gmMap g) ≫ (UnivGmEll.eGm.{w, v} Y₀).hom := by
  apply ((ReaderTateB.adj (schemeLift.{w, v}.map g)).homEquiv _ _).injective
  refine (Adjunction.homEquiv_naturality_left _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg ((ReaderTateB.adj (schemeLift.{w, v}.map g)).homEquiv _ _)
    (Category.assoc _ _ _).symm).trans (Adjunction.homEquiv_naturality_right _ _ _)).symm
  refine Eq.trans ?_ (congrArg (· ≫ (ReaderTateB.push (schemeLift.{w, v}.map g)).map (UnivGmEll.eGm.{w, v} Y₀).hom)
    (homEquiv_mate (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g)) (UnivKappaLift.pushSqB.{w, v} g)
      (ReaderTateB.gmMap g))).symm
  exact (transpose_lift.{w, v} g).trans (Category.assoc _ _ _).symm

/-- **Reader B's `muMap` along the universe lift**, with `UnivGmEll.muOf eGm`. -/
theorem muMap_lift (N : ℕ) :
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).map (UnivGmEll.muOf.{w, v} Z₀ (UnivGmEll.eGm.{w, v} Z₀) N).hom ≫
        ReaderTateB.muMap (schemeLift.{w, v}.map g) N =
      (UnivPullHLift.pullLiftB.{w, v} g).hom.app (ReaderTateB.mu Z₀ N) ≫
        (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.muMap g N) ≫
          (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N).hom := by
  exact kernel_square (UnivPullHLift.pullLiftB.{w, v} g).hom
    (inferInstance : Mono (kernel.ι (N • 𝟙 (UnivGmLift.Gm (schemeLift.{w, v}.obj Y₀))))) (ReaderTateB.muMap_ι g N)
    (ReaderTateB.muMap_ι (schemeLift.{w, v}.map g) N) (UnivGmEll.muOf_hom_ι.{w, v} Z₀ (UnivGmEll.eGm.{w, v} Z₀) N)
    (UnivGmEll.muOf_hom_ι.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N) (gmMap_lift.{w, v} g)

end GmMap

end

end UnivGmMapLift
