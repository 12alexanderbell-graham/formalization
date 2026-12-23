import Closure.TateBPullH
import Closure.TateBConst

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's constant comparison `kappa` is reader B's `constMap` (run 2026-12-23T1827Z)

Piece (c), step (i) of the closure plan (`STATE.md`, run 2026-12-23T1627Z). At universe 0.

`TateBPullH.pullZ_proj_eq` computes each level of OpenAI's `T.pullZ g` with reader B's pullback functor and reader B's
`muMap`, up to one datum of OpenAI's: `kappa p = (p.constant ℤ).inv ≫ (starIso p).hom.app _`, a map
`ℤ_Y → pullB g ℤ_Z` that OpenAI pins only by `InverseImage.canonical` (its transpose sends generators to
generators). Proved here (Lean facts, standard axioms):

* `cI_generator`: the comparison `cI Y : congrU(ℤ_Y) ≅ ℤ_Y` of `SheafHTransport.constIso` (the one `hEquivU` uses)
  sends the generator over `up U` to OpenAI's `generator` over `U`;
* `inv_kappa_eq`: for EVERY `p : InverseImage g`, the inverse of `kappa p` is reader B's `rB g = inv (constMap g)`,
  carried to Mathlib's site through `cI` and `congrU`'s unit;
* `kappa_eq`: hence `kappa p = cI_Y⁻¹ ≫ congrU(constMap g) ≫ congrU(pull(ε⁻¹)) ≫ pullB(cI_Z)`: OpenAI's constant
  comparison is reader B's, for every `InverseImage`, so `pullZ_proj_eq` has no datum of OpenAI's left.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBKappa

noncomputable section

variable {Y Z : Scheme.{0}}

/-- The generator over `U` of reader B's constant sheaf `ℤ` (a section of its sheafified constant presheaf). -/
abbrev genB (Y : Scheme.{0}) (V : ReaderTateB.Et Y) :
    small ℤ ⟶ (ReaderTateB.ZZ Y).obj.obj (op V) :=
  (toSheafify (ReaderTateB.J Y) ((Functor.const _).obj (small ℤ))).app (op V)

/-- The comparison of constant sheaves along `congrU`, as `SheafHTransport.hEquivU` uses it. -/
def cI (Y : Scheme.{0}) :
    (SheafHTransport.congrU Y).functor.obj (ReaderTateB.ZZ Y) ≅ (Const Y).obj (small ℤ) :=
  ((SheafHTransport.constIso.{1, 0, 1, 1, 1} (SheafHTransport.JU Y) Y.smallEtaleTopology
    (ULiftHom.equiv.symm : SheafHTransport.EtU Y ≌ Y.Etale) (SheafHTransport.isTerminalTopU Y) :
      constantSheaf (SheafHTransport.JU Y) AddCommGrpCat.{1} ⋙ _ ≅
        constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1})).app (small ℤ)

/-- `cI` at the terminal object: the generator goes to the generator. -/
lemma cI_generator_top :
    genB Y (SheafHTransport.topU Y) ≫ (cI Y).hom.hom.app (op (Scheme.Etale.mk (𝟙 Y))) =
      generator (small ℤ) (Scheme.Etale.mk (𝟙 Y)) := by
  have h1 := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((constantSheafAdj (SheafHTransport.JU Y) AddCommGrpCat.{1} (SheafHTransport.isTerminalTopU Y)).comp
      (SheafHTransport.congrU Y).toAdjunction)
    ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{1}
      ((SheafHTransport.isTerminalTopU Y).isTerminalObj
        (ULiftHom.equiv.symm : SheafHTransport.EtU Y ≌ Y.Etale).functor)).ofNatIsoRight
      (NatIso.ofComponents (fun G => Iso.refl _) (by intros; rfl))) (small ℤ)
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, ConstGen.homEquiv_generator, ← Adjunction.homEquiv_id,
    Adjunction.homEquiv_ofNatIsoRight_apply, ConstGen.homEquiv_generator, Adjunction.homEquiv_unit] at h1
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h1
  have hu : ((SheafHTransport.congrU Y).toAdjunction.unit.app
      ((constantSheaf (SheafHTransport.JU Y) AddCommGrpCat.{1}).obj (small ℤ))).hom.app
        (op (SheafHTransport.topU Y)) = 𝟙 _ :=
    TateBGmPull.unitHom_app _ _
  have hX : (cI Y).hom.hom.app (op (Scheme.Etale.mk (𝟙 Y))) =
      ((SheafHTransport.congrU Y).toAdjunction.unit.app
        ((constantSheaf (SheafHTransport.JU Y) AddCommGrpCat.{1}).obj (small ℤ))).hom.app
          (op (SheafHTransport.topU Y)) ≫
        ((SheafHTransport.congrU Y).inverse.map (cI Y).hom).hom.app (op (SheafHTransport.topU Y)) := by
    rw [hu]
    exact (Category.id_comp _).symm
  rw [hX]
  refine h1.trans ?_
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.comp_id _)

/-- **`cI` sends generators to generators**, over every étale `U → Y`. -/
lemma cI_generator (U : Y.Etale) :
    genB Y ((ReaderTateB.up Y).obj U) ≫ (cI Y).hom.hom.app (op U) = generator (small ℤ) U := by
  have hT' : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
    (SheafHTransport.isTerminalTopU Y).isTerminalObj (ULiftHom.equiv.symm : SheafHTransport.EtU Y ≌ Y.Etale).functor
  let a : U ⟶ Scheme.Etale.mk (𝟙 Y) := hT'.from U
  have e1 : genB Y ((ReaderTateB.up Y).obj U) = genB Y (SheafHTransport.topU Y) ≫
      ((SheafHTransport.congrU Y).functor.obj (ReaderTateB.ZZ Y)).obj.map a.op :=
    (ConstGen.generator_map (ReaderTateB.J Y) (small ℤ) ((ReaderTateB.up Y).map a).op).symm
  have e3 := (cI Y).hom.hom.naturality a.op
  have e5 := ConstGen.generator_map Y.smallEtaleTopology (small ℤ) a.op
  refine (congrArg (· ≫ _) e1).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e3).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) cI_generator_top).trans e5)))

/-- The same, for the inverse. -/
lemma generator_cI_inv (U : Y.Etale) :
    generator (small ℤ) U ≫ (cI Y).inv.hom.app (op U) = genB Y ((ReaderTateB.up Y).obj U) := by
  have h : (cI Y).hom.hom.app (op U) ≫ (cI Y).inv.hom.app (op U) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
    rfl
  rw [← cI_generator]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))

variable (g : Y ⟶ Z)

/-- The unit of `congrU` at reader B's constant sheaf (the identity on sections, `TateBGmPull.unitInv_app`). -/
abbrev eps (Z : Scheme.{0}) :
    (SheafHTransport.congrU Z).inverse.obj ((SheafHTransport.congrU Z).functor.obj (ReaderTateB.ZZ Z)) ⟶
      ReaderTateB.ZZ Z :=
  (SheafHTransport.congrU Z).unitIso.inv.app _

/-- Reader B's `rB g = inv (constMap g)`, carried to Mathlib's site: a map `pullB g ℤ_Z → ℤ_Y`. -/
def Xb : (TateBPull.pullB g).obj ((Const Z).obj (small ℤ)) ⟶ (Const Y).obj (small ℤ) :=
  (TateBPull.pullB g).map (cI Z).inv ≫
    (SheafHTransport.congrU Y).functor.map ((ReaderTateB.pull g).map (eps Z) ≫ TateBConst.rB g) ≫ (cI Y).hom

/-- `cI Y` transposed along `congrU Y`. -/
abbrev zetaC (Y : Scheme.{0}) :
    ReaderTateB.ZZ Y ⟶ (SheafHTransport.congrU Y).inverse.obj ((Const Y).obj (small ℤ)) :=
  (SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ (cI Y).hom

lemma transpose_Xb :
    (ReaderTateB.adj g).homEquiv _ _ ((SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ (Xb g)) =
      (SheafHTransport.congrU Z).inverse.map (cI Z).inv ≫ eps Z ≫
        (ReaderTateB.adj g).homEquiv _ _ (TateBConst.rB g) ≫ (ReaderTateB.push g).map (zetaC Y) := by
  have h1 : (SheafHTransport.congrU Y).toAdjunction.homEquiv _ _ (Xb g) =
      (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).inverse.map (cI Z).inv) ≫
        ((ReaderTateB.pull g).map (eps Z) ≫ TateBConst.rB g) ≫ zetaC Y := by
    unfold Xb
    change (SheafHTransport.congrU Y).toAdjunction.homEquiv _ _
      ((SheafHTransport.congrU Y).functor.map
          ((ReaderTateB.pull g).map ((SheafHTransport.congrU Z).inverse.map (cI Z).inv)) ≫
        (SheafHTransport.congrU Y).functor.map ((ReaderTateB.pull g).map (eps Z) ≫ TateBConst.rB g) ≫
          (cI Y).hom) = _
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
  rw [h1, Adjunction.homEquiv_naturality_left, Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]

/-- `push (zetaC Y)` on sections is `cI Y`. -/
lemma push_zetaC (U : Z.Etale) :
    ((ReaderTateB.push g).map (zetaC Y)).hom.app (op ((ReaderTateB.up Z).obj U)) =
      (cI Y).hom.hom.app (op ((baseChange g).obj U)) := by
  change ((SheafHTransport.congrU Y).unitIso.hom.app _ ≫
      (SheafHTransport.congrU Y).inverse.map (cI Y).hom).hom.app
    (op ((ReaderTateB.siteMap g).obj ((ReaderTateB.up Z).obj U))) = _
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, TateBGmPull.unitHom_app]
  exact Category.id_comp _

/-- The transpose of `Xb g` on sections. -/
lemma Xb_app [(baseChange g).IsContinuous Z.smallEtaleTopology Y.smallEtaleTopology] (U : Z.Etale) :
    ((TateBPull.adjT g).homEquiv _ _ (Xb g)).hom.app (op U) =
      (cI Z).inv.hom.app (op U) ≫
        ((ReaderTateB.adj g).homEquiv _ _ (TateBConst.rB g)).hom.app (op ((ReaderTateB.up Z).obj U)) ≫
          (cI Y).hom.hom.app (op ((baseChange g).obj U)) := by
  rw [TateBPull.adjT_homEquiv, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  refine (Category.comp_id _).trans ?_
  rw [TateBGmPull.adjB_app, transpose_Xb]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [TateBGmPull.unitInv_app, push_zetaC]
  erw [Category.id_comp]
  rfl

/-- **OpenAI's constant comparison, inverted, is reader B's**: for every `p : InverseImage g`,
`(starIso p)⁻¹ ≫ p.constant ℤ` is `Xb g`. -/
theorem X_eq (p : InverseImage g) :
    (TateBPull.starIso p).inv.app _ ≫ (p.constant (small ℤ)).hom = Xb g := by
  haveI := p.continuous
  apply ((TateBPull.adjT g).homEquiv _ _).injective
  refine ConstGen.toSheafify_const_hom_ext Z.smallEtaleTopology (small ℤ) _ _ (fun U => ?_)
  rcases U with ⟨U⟩
  rw [← TateBPull.homEquiv_star]
  refine (p.canonical (small ℤ) U).trans ?_
  rw [Xb_app]
  have s1 := generator_cI_inv (Y := Z) U
  have s2 := TateBConst.rB_canonical g ((ReaderTateB.up Z).obj U)
  have s3 := cI_generator (Y := Y) ((baseChange g).obj U)
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) s1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) s2).trans ?_
  exact s3

/-- `kappa p` composed with `Xb g` is the identity. -/
theorem kappa_comp_Xb (p : InverseImage g) : TateBPullH.kappa p ≫ Xb g = 𝟙 _ := by
  rw [← X_eq g p]
  simp only [TateBPullH.kappa, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id]

/-- **Reader B's constant comparison, carried to Mathlib's site**: `ℤ_Y → pullB g ℤ_Z` built from reader B's
`constMap g` (the adjoint of the global section `1`), `congrU`'s unit and `cI`; no datum of OpenAI's. -/
def kappaB : (Const Y).obj (small ℤ) ⟶ (TateBPull.pullB g).obj ((Const Z).obj (small ℤ)) :=
  (cI Y).inv ≫ (SheafHTransport.congrU Y).functor.map (ReaderTateB.constMap g ≫
      (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.hom.app (ReaderTateB.ZZ Z))) ≫
    (TateBPull.pullB g).map (cI Z).hom

lemma rB_comp_constMap : TateBConst.rB g ≫ ReaderTateB.constMap g = 𝟙 _ := by
  haveI := ReaderTateB.isIso_constMap g
  rw [← TateBConst.inv_constMap]
  exact IsIso.inv_hom_id _

theorem Xb_comp_kappaB : Xb g ≫ kappaB g = 𝟙 _ := by
  have h : (ReaderTateB.pull g).map (eps Z) ≫ TateBConst.rB g ≫ ReaderTateB.constMap g ≫
      (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.hom.app (ReaderTateB.ZZ Z)) = 𝟙 _ := by
    rw [reassoc_of% (rB_comp_constMap g), ← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  simp only [Xb, kappaB, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, Category.assoc, h, CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- **OpenAI's constant comparison is reader B's**: for every `p : InverseImage g`, `kappa p = kappaB g`. -/
theorem kappa_eq (p : InverseImage g) : TateBPullH.kappa p = kappaB g :=
  calc TateBPullH.kappa p = TateBPullH.kappa p ≫ (Xb g ≫ kappaB g) := by rw [Xb_comp_kappaB, Category.comp_id]
    _ = (TateBPullH.kappa p ≫ Xb g) ≫ kappaB g := (Category.assoc _ _ _).symm
    _ = kappaB g := by rw [kappa_comp_Xb, Category.id_comp]

variable {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ)

/-- **OpenAI's `pullZ`, level by level, with no datum of OpenAI's**: reader B's pullback functor (carried), reader B's
`muMap` (`TateBCoeff.coeffB`) and reader B's constant comparison (`kappaB`), for every `T : Kummer P ℓ`. -/
theorem pullZ_proj_eqB (x : T.HZ Z) (n : ℕ) :
    T.proj n (T.pullZ g x) =
      (Ext.mk₀ (kappaB g)).comp (((T.proj n x).mapExactFunctor (TateBPull.pullB g)).comp
        (Ext.mk₀ (TateBCoeff.coeffB g T n)) (add_zero 2)) (zero_add 2) := by
  rw [TateBPullH.pullZ_proj_eq, kappa_eq]

end

end TateBKappa
