import Closure.TateBKummer
import Closure.TateBPull

/-!
# O176 TateDivisorsSurface, reader B: pulling back 𝔾_m (run 2026-12-23T1627Z)

Piece (c)(ii) of the closure plan, its 𝔾_m part. At universe 0.

OpenAI pins `Kummer.coeff f n` (the map `f^* F_Y(n) → F_X(n)`) by `Kummer.canonical`: on sections over every étale
`U → Y`, after the inclusion into `g X` and `Gm.sections`, it is `unitMap (pullback.fst U.hom f)`, the pullback of
units. Reader B's `gmMap g : g^* 𝔾_m → 𝔾_m` is the sheafified pullback of units (`ReaderTateB.unitsMap`).

Proved here: `transpose_sections`: for every `GZ : Gm Z`, `GY : Gm Y`, reader B's `gmMap g`, carried to Mathlib's site
through `gmIso` and transposed by reader B's carried adjunction (`TateBPull.adjB`), is on sections exactly
`unitMap (pullback.fst U.hom g)` after `GY.sections`: the property `Kummer.canonical` states for OpenAI's `coeff`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBGmPull

noncomputable section

variable {Y Z : Scheme.{0}} (g : Y ⟶ Z)

/-! ### The unit and counit of `congrU` are the identity on sections -/

lemma unitInv_app (F : Sheaf (SheafHTransport.JU Z) AddCommGrpCat.{1}) (V : (SheafHTransport.EtU Z)ᵒᵖ) :
    ((SheafHTransport.congrU Z).unitIso.inv.app F).hom.app V = 𝟙 _ := by
  simp only [SheafHTransport.congrU, Equivalence.sheafCongr_unitIso,
    Equivalence.sheafCongr.unitIso_inv_app_hom_app]
  exact CategoryTheory.Functor.map_id _ _

lemma unitHom_app (F : Sheaf (SheafHTransport.JU Z) AddCommGrpCat.{1}) (V : (SheafHTransport.EtU Z)ᵒᵖ) :
    ((SheafHTransport.congrU Z).unitIso.hom.app F).hom.app V = 𝟙 _ := by
  simp only [SheafHTransport.congrU, Equivalence.sheafCongr_unitIso,
    Equivalence.sheafCongr.unitIso_hom_app_hom_app]
  exact CategoryTheory.Functor.map_id _ _

lemma counitHom_app (G : EtSh Z) (V : Z.Etaleᵒᵖ) :
    ((SheafHTransport.congrU Z).counitIso.hom.app G).hom.app V = 𝟙 _ := by
  simp only [SheafHTransport.congrU, Equivalence.sheafCongr_counitIso,
    Equivalence.sheafCongr.counitIso_hom_app_hom_app]
  exact CategoryTheory.Functor.map_id _ _

lemma counitInv_app (G : EtSh Z) (V : Z.Etaleᵒᵖ) :
    ((SheafHTransport.congrU Z).counitIso.inv.app G).hom.app V = 𝟙 _ := by
  simp only [SheafHTransport.congrU, Equivalence.sheafCongr_counitIso,
    Equivalence.sheafCongr.counitIso_inv_app_hom_app]
  exact CategoryTheory.Functor.map_id _ _

/-! ### Reader B's transpose of `gmMap` -/

/-- Reader B's transpose of `gmMap` on one section: on the class of a unit it is the class of the pulled-back
unit (`toSheafify ≫ transpose = unitsMap ≫ toSheafify`). -/
lemma transpose_app (V : (ReaderTateB.Et Z)ᵒᵖ) (y : (ReaderTateB.unitsPresheaf Z).obj V) :
    ((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom.app V
        ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app V y) =
      (toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)).app (op ((ReaderTateB.siteMap g).obj V.unop))
        ((ReaderTateB.unitsMap g).app V y) := by
  have key : ∀ (S : ReaderTateB.Sh Z)
      (θ : ReaderTateB.unitsPresheaf Z ⟶ (sheafToPresheaf (ReaderTateB.J Z) AddCommGrpCat.{1}).obj S)
      (V : (ReaderTateB.Et Z)ᵒᵖ) (y : (ReaderTateB.unitsPresheaf Z).obj V),
      (((sheafificationAdjunction (ReaderTateB.J Z) AddCommGrpCat.{1}).homEquiv _ _).symm θ).hom.app V
        ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app V y) = θ.app V y := by
    intro S θ V y
    have := ((sheafificationAdjunction (ReaderTateB.J Z) AddCommGrpCat.{1}).homEquiv _ _).apply_symm_apply θ
    rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
    exact ConcreteCategory.congr_hom (NatTrans.congr_app this V) y
  unfold ReaderTateB.gmMap
  erw [Equiv.apply_symm_apply]
  exact key _ _ V y

/-- `gmIso` on a section coming from the units presheaf: `toSheafify` then `gmIso` is `compEquiv`. -/
lemma gmIso_toSheafify (G : Gm Y) (U : Y.Etale) (y : (TateBKummer.W Y).obj (op U)) :
    (TateBKummer.gmIso G).hom.hom.app (op U)
        ((toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)).app (op ((ReaderTateB.up Y).obj U)) y) =
      TateBKummer.compEquiv G U y := by
  have h : toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y) ≫
      (sheafToPresheaf (ReaderTateB.J Y) AddCommGrpCat.{1}).map
        ((presheafToSheaf (ReaderTateB.J Y) AddCommGrpCat.{1}).map (TateBKummer.unitsIso G).hom ≫
          (sheafificationAdjunction (ReaderTateB.J Y) AddCommGrpCat.{1}).counit.app
            ((SheafHTransport.congrU Y).inverse.obj G.sheaf)) = (TateBKummer.unitsIso G).hom := by
    rw [Functor.map_comp, ← sheafificationAdjunction_unit_app, ← Category.assoc, Adjunction.unit_naturality,
      Category.assoc]
    have rt := (sheafificationAdjunction (ReaderTateB.J Y) AddCommGrpCat.{1}).right_triangle_components
      ((SheafHTransport.congrU Y).inverse.obj G.sheaf)
    exact (congrArg ((TateBKummer.unitsIso G).hom ≫ ·) rt).trans (Category.comp_id _)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ((ReaderTateB.up Y).obj U))) y
  have e : (TateBKummer.gmIso G).hom.hom.app (op U) =
      ((presheafToSheaf (ReaderTateB.J Y) AddCommGrpCat.{1}).map (TateBKummer.unitsIso G).hom ≫
          (sheafificationAdjunction (ReaderTateB.J Y) AddCommGrpCat.{1}).counit.app
            ((SheafHTransport.congrU Y).inverse.obj G.sheaf)).hom.app (op ((ReaderTateB.up Y).obj U)) ≫
        ((SheafHTransport.congrU Y).counitIso.hom.app G.sheaf).hom.app (op U) := rfl
  rw [e, counitHom_app]
  erw [Category.comp_id]
  exact h2

/-- The carried transpose on sections. -/
lemma adjB_app {A : EtSh Z} {B : EtSh Y} (x : (TateBPull.pullB g).obj A ⟶ B) (U : Z.Etale) :
    ((TateBPull.adjB g).homEquiv A B x).hom.app (op U) =
      ((ReaderTateB.adj g).homEquiv _ _ ((SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ x)).hom.app
        (op ((ReaderTateB.up Z).obj U)) := by
  simp only [TateBPull.adjB, Adjunction.comp_homEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit]
  change ((SheafHTransport.congrU Z).counitIso.inv.app A ≫ (SheafHTransport.congrU Z).functor.map _).hom.app
    (op U) = _
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, counitInv_app]
  exact Category.id_comp _

variable (GY : Gm Y)

/-- Reader B's `gmMap g`, carried to Mathlib's site and composed with `gmIso` (target OpenAI's `GY.sheaf`). -/
def gamma : (TateBPull.pullB g).obj ((SheafHTransport.congrU Z).functor.obj (ReaderTateB.Gm Z)) ⟶ GY.sheaf :=
  (SheafHTransport.congrU Y).functor.map
      ((ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.Gm Z)) ≫
        ReaderTateB.gmMap g) ≫ (TateBKummer.gmIso GY).hom

/-- `gmIso GY` transposed along `congrU Y`. -/
abbrev zeta : ReaderTateB.Gm Y ⟶ (SheafHTransport.congrU Y).inverse.obj GY.sheaf :=
  (SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ (TateBKummer.gmIso GY).hom

lemma transpose_gamma :
    (ReaderTateB.adj g).homEquiv _ _ ((SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ (gamma g GY)) =
      (SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.Gm Z) ≫
        (ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g) ≫ (ReaderTateB.push g).map (zeta GY) := by
  rw [gamma, Adjunction.homEquiv_naturality_left, Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]

lemma push_zeta (U : Z.Etale) :
    ((ReaderTateB.push g).map (zeta GY)).hom.app (op ((ReaderTateB.up Z).obj U)) =
      (TateBKummer.gmIso GY).hom.hom.app (op ((baseChange g).obj U)) := by
  change ((SheafHTransport.congrU Y).unitIso.hom.app _ ≫
      (SheafHTransport.congrU Y).inverse.map (TateBKummer.gmIso GY).hom).hom.app
    (op ((ReaderTateB.siteMap g).obj ((ReaderTateB.up Z).obj U))) = _
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, unitHom_app]
  exact Category.id_comp _

/-- **Reader B's pullback of 𝔾_m is the pullback of units on sections**, after `gmIso`: for every `GY : Gm Y`,
every étale `U → Z` and every unit `y` of `Γ(U, 𝒪)`, the carried transpose of `gmMap g`, applied to the class of `y`
and read through `GY.sections`, is `unitMap (pullback.fst U.hom g) y`. -/
theorem transpose_sections (U : Z.Etale) (y : (TateBKummer.W Z).obj (op U)) :
    (GY.sections ((baseChange g).obj U)
        (((TateBPull.adjB g).homEquiv _ _ (gamma g GY)).hom.app (op U)
          ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app
            (op ((ReaderTateB.up Z).obj U)) y))).toMul =
      unitMap (pullback.fst U.hom g) (Additive.toMul (ULift.down y)) := by
  rw [adjB_app, transpose_gamma]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    NatTrans.comp_app, unitInv_app]
  erw [Category.id_comp]
  have E : (ConcreteCategory.hom
      (((ReaderTateB.adj g).homEquiv _ _ (ReaderTateB.gmMap g)).hom.app (op ((ReaderTateB.up Z).obj U)) ≫
        ((ReaderTateB.push g).map (zeta GY)).hom.app (op ((ReaderTateB.up Z).obj U))))
      ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app (op ((ReaderTateB.up Z).obj U)) y) =
      (TateBKummer.gmIso GY).hom.hom.app (op ((baseChange g).obj U))
        ((toSheafify (ReaderTateB.J Y) (ReaderTateB.unitsPresheaf Y)).app
          (op ((ReaderTateB.up Y).obj ((baseChange g).obj U)))
          ((ReaderTateB.unitsMap g).app (op ((ReaderTateB.up Z).obj U)) y)) :=
    (congrArg (ConcreteCategory.hom (((ReaderTateB.push g).map (zeta GY)).hom.app
        (op ((ReaderTateB.up Z).obj U)))) (transpose_app g _ y)).trans
      (ConcreteCategory.congr_hom (push_zeta g GY U) _)
  refine (congrArg (fun z => Additive.toMul (GY.sections ((baseChange g).obj U) z)) E).trans ?_
  refine (congrArg (fun z => Additive.toMul (GY.sections ((baseChange g).obj U) z))
    (gmIso_toSheafify GY ((baseChange g).obj U) _)).trans ?_
  refine (congrArg Additive.toMul (TateBKummer.sections_compEquiv GY _ _)).trans ?_
  rfl

end

end TateBGmPull
