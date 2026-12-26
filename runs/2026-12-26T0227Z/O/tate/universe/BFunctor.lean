import Readings.TateB
import Closure.ExtComp

/-!
# O176 TateDivisorsSurface, reader B: reader B's pullback is functorial, at EVERY universe (run 2026-12-26T0227Z)

Run 2026-12-23T2027Z's `TateBFunctor` (universe 0, importing OpenAI through `TateBGmPull`) with `Scheme.{0}`,
`AddCommGrpCat.{1}` replaced by `Scheme.{u}`, `AddCommGrpCat.{u + 1}`, and `TateBGmPull.transpose_app` replaced by
`transpose_app` below (from run 2026-12-25T2227Z's `UnivGmMapLift.transpose_gmMap`, copied here so that this module
imports reader B and Mathlib only). Original text follows.


Piece (c)(iv): reader B's cycle classes are fixed by every `σ` (`conj σ ≫ fst = fst`), which needs
`pullH a ∘ pullH b = pullH (a ≫ b)` for reader B's pullbacks. Reader B's `pull g` is Mathlib's abstract
`Functor.sheafPullback` (a chosen left adjoint of `push g`), so the comparison is built from adjunctions:

* `eps a b : siteMap b ⋙ siteMap a ≅ siteMap (a ≫ b)` (Mathlib's `MorphismProperty.Over.pullbackComp`);
* `pushIso a b : push a ⋙ push b ≅ push (a ≫ b)`;
* `theta a b : pull (a ≫ b) ≅ pull b ⋙ pull a` (`Adjunction.leftAdjointUniq`);
* `transpose_theta`: transposing `theta.hom ≫ h` is transposing `h` along the composite adjunction.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

set_option backward.isDefEq.respectTransparency.types false

universe u

namespace UnivTateBFunctor

noncomputable section

section Transpose

/-- Copied from `UnivGmMapLift.toSheafify_homEquiv_symm` (run 2026-12-25T2227Z). -/
theorem toSheafify_homEquiv_symm {X : Scheme.{u}} (S : ReaderTateB.Sh X)
    (t : ReaderTateB.unitsPresheaf X ⟶ (sheafToPresheaf (ReaderTateB.J X) AddCommGrpCat.{u + 1}).obj S) :
    toSheafify (ReaderTateB.J X) (ReaderTateB.unitsPresheaf X) ≫
      (((sheafificationAdjunction (ReaderTateB.J X) AddCommGrpCat.{u + 1}).homEquiv _ _).symm t).hom = t := by
  have := ((sheafificationAdjunction (ReaderTateB.J X) AddCommGrpCat.{u + 1}).homEquiv _ _).apply_symm_apply t
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
  exact this

/-- Copied from `UnivGmMapLift.transpose_gmMap` (run 2026-12-25T2227Z): reader B's transpose of `gmMap g`, on
classes of units, is the class of the pulled-back unit. -/
theorem transpose_gmMap {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z) ≫
      ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom =
    ReaderTateB.unitsMap g ≫
      Functor.whiskerLeft (ReaderTateB.siteMap g).op (toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)) := by
  unfold ReaderTateB.gmMap
  erw [Equiv.apply_symm_apply]
  exact toSheafify_homEquiv_symm _ _

/-- The element form of `transpose_gmMap` (run 2026-12-23T1627Z's `TateBGmPull.transpose_app`, at every universe). -/
lemma transpose_app {Y Z : Scheme.{u}} (g : Y ⟶ Z) (V : (ReaderTateB.Et Z)ᵒᵖ)
    (y : (ReaderTateB.unitsPresheaf Z).obj V) :
    ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom.app V
        ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app V y) =
      (toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)).app (op ((ReaderTateB.siteMap g).obj V.unop))
        ((ReaderTateB.unitsMap g).app V y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (transpose_gmMap g) V) y

end Transpose

variable {Y' Y X : Scheme.{u}} (a : Y' ⟶ Y) (b : Y ⟶ X)

/-- Base change along `b` then `a` is base change along `a ≫ b`, on reader B's sites. -/
def eps : ReaderTateB.siteMap b ⋙ ReaderTateB.siteMap a ≅ ReaderTateB.siteMap (a ≫ b) :=
  Functor.isoWhiskerLeft (ReaderTateB.down X)
    (Functor.isoWhiskerRight (MorphismProperty.Over.pullbackComp a b).symm (ReaderTateB.up Y'))

/-- Pushforward along `a` then `b` is pushforward along `a ≫ b`. -/
def pushIso : ReaderTateB.push a ⋙ ReaderTateB.push b ≅ ReaderTateB.push (a ≫ b) :=
  Functor.sheafPushforwardContinuousComp' (eps a b) AddCommGrpCat.{u + 1} (ReaderTateB.J X) (ReaderTateB.J Y)
    (ReaderTateB.J Y')

/-- The composite adjunction, with right adjoint `push (a ≫ b)`. -/
def adjC : ReaderTateB.pull b ⋙ ReaderTateB.pull a ⊣ ReaderTateB.push (a ≫ b) :=
  ((ReaderTateB.adj b).comp (ReaderTateB.adj a)).ofNatIsoRight (pushIso a b)

/-- **Reader B's pullback along `a ≫ b` is pullback along `b`, then along `a`.** -/
def theta : ReaderTateB.pull (a ≫ b) ≅ ReaderTateB.pull b ⋙ ReaderTateB.pull a :=
  (ReaderTateB.adj (a ≫ b)).leftAdjointUniq (adjC a b)

lemma transpose_theta {W : ReaderTateB.Sh X} {F : ReaderTateB.Sh Y'}
    (h : (ReaderTateB.pull b ⋙ ReaderTateB.pull a).obj W ⟶ F) :
    (ReaderTateB.adj (a ≫ b)).homEquiv _ _ ((theta a b).hom.app W ≫ h) = (adjC a b).homEquiv _ _ h := by
  rw [Adjunction.homEquiv_naturality_right, theta, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]

lemma transpose_adjC {W : ReaderTateB.Sh X} {V : ReaderTateB.Sh Y} {F : ReaderTateB.Sh Y'}
    (u : (ReaderTateB.pull b).obj W ⟶ V) (v : (ReaderTateB.pull a).obj V ⟶ F) :
    (adjC a b).homEquiv _ _ ((ReaderTateB.pull a).map u ≫ v) =
      (ReaderTateB.adj b).homEquiv _ _ u ≫ (ReaderTateB.push b).map ((ReaderTateB.adj a).homEquiv _ _ v) ≫
        (pushIso a b).hom.app F := by
  rw [adjC, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Category.assoc]

/-- `pushIso` on sections: restriction along `eps⁻¹`. -/
lemma pushIso_app (F : ReaderTateB.Sh Y') (V : (ReaderTateB.Et X)ᵒᵖ) :
    ((pushIso a b).hom.app F).hom.app V = F.obj.map ((eps a b).inv.app V.unop).op := rfl

/-- On units: pulling back along `b`, then along `a`, then restricting along `eps⁻¹`, is pulling back along
`a ≫ b` (`MorphismProperty.Over.pullbackComp_left_fst_fst`). -/
lemma units_comp (V : (ReaderTateB.Et X)ᵒᵖ) (y : (ReaderTateB.unitsPresheaf X).obj V) :
    (ReaderTateB.unitsPresheaf Y').map ((eps a b).inv.app V.unop).op
        ((ReaderTateB.unitsMap a).app (op ((ReaderTateB.siteMap b).obj V.unop))
          ((ReaderTateB.unitsMap b).app V y)) =
      (ReaderTateB.unitsMap (a ≫ b)).app V y := by
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  have h := MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale.{u}) (Q := ⊤) a b
    ((ReaderTateB.down X).obj V.unop)
  have h2 := congrArg (fun m => m.appTop) h
  simp only [Scheme.Hom.comp_appTop] at h2
  exact ConcreteCategory.congr_hom h2 _

/-- **`gmMap` is compatible with `theta`.** -/
theorem gm_compat :
    (theta a b).hom.app (ReaderTateB.Gm X) ≫ (ReaderTateB.pull a).map (ReaderTateB.gmMap b) ≫
      ReaderTateB.gmMap a = ReaderTateB.gmMap (a ≫ b) := by
  apply ((ReaderTateB.adj (a ≫ b)).homEquiv _ _).injective
  rw [transpose_theta, transpose_adjC]
  apply ((sheafificationAdjunction (ReaderTateB.J X) AddCommGrpCat.{u + 1}).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  ext V y
  have e1 := transpose_app b V y
  have e2 := transpose_app a (op ((ReaderTateB.siteMap b).obj V.unop)) ((ReaderTateB.unitsMap b).app V y)
  have e3 := transpose_app (a ≫ b) V y
  have nat := ConcreteCategory.congr_hom
    ((toSheafify (ReaderTateB.J Y') (ReaderTateB.unitsPresheaf Y')).naturality ((eps a b).inv.app V.unop).op)
    ((ReaderTateB.unitsMap a).app (op ((ReaderTateB.siteMap b).obj V.unop)) ((ReaderTateB.unitsMap b).app V y))
  change ((pushIso a b).hom.app (ReaderTateB.Gm Y')).hom.app V
      ((((ReaderTateB.push b).map ((ReaderTateB.adj a).homEquiv _ _ (ReaderTateB.gmMap a))).hom.app V)
        ((((ReaderTateB.adj b).homEquiv _ _ (ReaderTateB.gmMap b)).hom.app V)
          ((toSheafify (ReaderTateB.J X) (ReaderTateB.unitsPresheaf X)).app V y))) =
    ((ReaderTateB.adj (a ≫ b)).homEquiv _ _ (ReaderTateB.gmMap (a ≫ b))).hom.app V
          ((toSheafify (ReaderTateB.J X) (ReaderTateB.unitsPresheaf X)).app V y)
  rw [e1, e3, pushIso_app]
  change (ReaderTateB.Gm Y').obj.map ((eps a b).inv.app V.unop).op
      ((((ReaderTateB.adj a).homEquiv _ _ (ReaderTateB.gmMap a)).hom.app (op ((ReaderTateB.siteMap b).obj V.unop)))
        ((toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)).app (op ((ReaderTateB.siteMap b).obj V.unop))
          ((ReaderTateB.unitsMap b).app V y))) = _
  rw [e2]
  exact nat.symm.trans (congrArg _ (units_comp a b V y))

end

end UnivTateBFunctor
