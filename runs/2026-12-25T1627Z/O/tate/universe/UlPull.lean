import Mathlib

/-!
# Pullback of sheaves commutes with change of coefficients (general tool)

Run 2026-12-25T1627Z, piece (u4), pullback part, the step the route called "the `ul` side needs the mate to be an
isomorphism". Mathlib only, no other import. For a continuous functor of sites `Φ : (C, J) ⥤ (D, K)` and a functor
of coefficients `U : A ⥤ B`:

* `isIso_mate_change₁`, `isIso_mate_change₂`: whether a mate is an isomorphism does not depend on the chosen left
  adjoints (Mathlib's `conjugateEquiv_mateEquiv_vcomp`, `mateEquiv_conjugateEquiv_vcomp`);
* `isIso_mate_sqSh`: the mate of `sheafToPresheaf ⋙ (· ⋙ U) = sheafCompose U ⋙ sheafToPresheaf` along any
  sheafification adjunctions is Mathlib's `sheafComposeNatTrans`, an isomorphism when `U` preserves sheafification;
* `isIso_mate_sqLan`: the mate of `(Φ.op ⋙ ·) ⋙ (· ⋙ U) = (· ⋙ U) ⋙ (Φ.op ⋙ ·)` along the left Kan extension
  adjunctions is an isomorphism when `U` preserves those Kan extensions (`isLeftKanExtension_iff_isIso`);
* **`isIso_mate_sqU`**: for ANY left adjoints `L_A ⊣ Φ_*` (coefficients `A`) and `L_B ⊣ Φ_*` (coefficients `B`),
  the mate `sheafCompose J U ⋙ L_B ⟶ L_A ⋙ sheafCompose K U` of the identity square
  `Φ_* ⋙ sheafCompose J U = sheafCompose K U ⋙ Φ_*` is an isomorphism, when `U` preserves sheafification on both
  sites and left Kan extensions along `Φ.op`: **pullback of sheaves commutes with `sheafCompose U`.** Proof: compose
  with the sheafification of the source site; the composite mate is, up to a change of adjoints, the composite of
  the Kan extension mate and the sheafification mate of the target site (`mateEquiv_hcomp`), both isomorphisms.

For reader B's `pull g` (values `AddCommGrpCat.{u + 1}`) and `U = AddCommGrpCat.uliftFunctor`, this is the `ul`
half of the pull square of `UnivEtaleSheaf.liftSh`; `UnivPushLift.isIso_pullSq` is the chain half.
-/

open CategoryTheory Functor TwoSquare

namespace UnivUlPull

section Change

variable {A : Type*} {B : Type*} {C : Type*} {D : Type*} [Category A] [Category B] [Category C] [Category D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ L₁' : A ⥤ B} {R₁ : B ⥤ A} {L₂ L₂' : C ⥤ D} {R₂ : D ⥤ C}

/-- Changing the left adjoint on the source side does not change whether a mate is an isomorphism. -/
theorem isIso_mate_change₁ (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁' ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (β : TwoSquare R₁ H G R₂)
    (h : IsIso ((mateEquiv adj₁' adj₂).symm β).natTrans) : IsIso ((mateEquiv adj₁ adj₂).symm β).natTrans := by
  let a : L₁' ⟶ L₁ := (conjugateEquiv adj₁ adj₁').symm (𝟙 R₁)
  have ha : conjugateEquiv adj₁ adj₁' a = 𝟙 R₁ := Equiv.apply_symm_apply _ _
  have key := conjugateEquiv_mateEquiv_vcomp adj₁ adj₁' adj₂ a ((mateEquiv adj₁' adj₂).symm β)
  rw [ha, Equiv.apply_symm_apply] at key
  have e : β.whiskerTop (𝟙 R₁) = β := by
    ext x
    simp [TwoSquare.whiskerTop]
  rw [e] at key
  have h2 : (mateEquiv adj₁ adj₂).symm β = ((mateEquiv adj₁' adj₂).symm β).whiskerLeft a := by
    exact (Equiv.symm_apply_eq _).mpr key.symm
  rw [h2]
  change IsIso (((mateEquiv adj₁' adj₂).symm β).natTrans ≫ whiskerRight a H)
  infer_instance

/-- Changing the left adjoint on the target side. -/
theorem isIso_mate_change₂ (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₂' : L₂' ⊣ R₂) (β : TwoSquare R₁ H G R₂)
    (h : IsIso ((mateEquiv adj₁ adj₂').symm β).natTrans) : IsIso ((mateEquiv adj₁ adj₂).symm β).natTrans := by
  let b : L₂ ⟶ L₂' := (conjugateEquiv adj₂' adj₂).symm (𝟙 R₂)
  have hb : conjugateEquiv adj₂' adj₂ b = 𝟙 R₂ := Equiv.apply_symm_apply _ _
  have key := mateEquiv_conjugateEquiv_vcomp adj₁ adj₂' adj₂ ((mateEquiv adj₁ adj₂').symm β) b
  rw [hb, Equiv.apply_symm_apply] at key
  have e : β.whiskerBottom (𝟙 R₂) = β := by
    ext x
    simp [TwoSquare.whiskerBottom]
  rw [e] at key
  have h2 : (mateEquiv adj₁ adj₂).symm β = ((mateEquiv adj₁ adj₂').symm β).whiskerRight b := by
    exact (Equiv.symm_apply_eq _).mpr key.symm
  rw [h2]
  change IsIso (whiskerLeft G b ≫ ((mateEquiv adj₁ adj₂').symm β).natTrans)
  infer_instance

end Change


section Sheafify

variable {C : Type*} [Category C] (J : GrothendieckTopology C) {A : Type*} [Category A] {B : Type*} [Category B]
  (U : A ⥤ B) [J.HasSheafCompose U]

/-- The identity square `sheafToPresheaf ⋙ (· ⋙ U) = sheafCompose U ⋙ sheafToPresheaf`. -/
def sqSh : TwoSquare (sheafToPresheaf J A) (sheafCompose J U) ((whiskeringRight Cᵒᵖ A B).obj U)
    (sheafToPresheaf J B) :=
  TwoSquare.mk _ _ _ _ { app := fun _ => 𝟙 _, naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- **Its mate is Mathlib's `sheafComposeNatTrans`, an isomorphism when `U` preserves sheafification.** -/
theorem isIso_mate_sqSh {G₁ : (Cᵒᵖ ⥤ A) ⥤ Sheaf J A} {G₂ : (Cᵒᵖ ⥤ B) ⥤ Sheaf J B}
    (adj₁ : G₁ ⊣ sheafToPresheaf J A) (adj₂ : G₂ ⊣ sheafToPresheaf J B) [J.PreservesSheafification U] :
    IsIso ((mateEquiv adj₁ adj₂).symm (sqSh J U)).natTrans := by
  have h : ((mateEquiv adj₁ adj₂).symm (sqSh J U)).natTrans = sheafComposeNatTrans J U adj₁ adj₂ := by
    refine NatTrans.ext (funext fun P => ?_)
    refine sheafComposeNatTrans_app_uniq J U adj₁ adj₂ P _ ?_
    have := unit_mateEquiv_symm adj₁ adj₂ (sqSh J U) P
    exact this.symm.trans (Category.comp_id _)
  rw [h]
  infer_instance

end Sheafify

section Lan

variable {C : Type*} [Category C] {D : Type*} [Category D] (Φ : C ⥤ D) {A : Type*} [Category A] {B : Type*}
  [Category B] (U : A ⥤ B)

/-- The identity square `(Φ.op ⋙ ·) ⋙ (· ⋙ U) = (· ⋙ U) ⋙ (Φ.op ⋙ ·)`. -/
def sqLan : TwoSquare ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj Φ.op) ((whiskeringRight Dᵒᵖ A B).obj U)
    ((whiskeringRight Cᵒᵖ A B).obj U) ((whiskeringLeft Cᵒᵖ Dᵒᵖ B).obj Φ.op) :=
  TwoSquare.mk _ _ _ _ { app := fun _ => 𝟙 _, naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- **The mate of `sqLan` along the left Kan extensions is an isomorphism when `U` preserves them.** -/
theorem isIso_mate_sqLan [∀ F : Cᵒᵖ ⥤ A, Φ.op.HasLeftKanExtension F] [∀ F : Cᵒᵖ ⥤ B, Φ.op.HasLeftKanExtension F]
    [∀ F : Cᵒᵖ ⥤ A, U.PreservesLeftKanExtension F Φ.op] :
    IsIso ((mateEquiv (Φ.op.lanAdjunction A) (Φ.op.lanAdjunction B)).symm (sqLan Φ U)).natTrans := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  let θ := ((mateEquiv (Φ.op.lanAdjunction A) (Φ.op.lanAdjunction B)).symm (sqLan Φ U)).natTrans
  have comm : Φ.op.lanUnit.app (F ⋙ U) ≫ Functor.whiskerLeft Φ.op (θ.app F) =
      Functor.whiskerRight (Φ.op.lanUnit.app F) U ≫ (Functor.associator _ _ _).hom := by
    have h := unit_mateEquiv_symm (Φ.op.lanAdjunction A) (Φ.op.lanAdjunction B) (sqLan Φ U) F
    rw [lanAdjunction_unit, lanAdjunction_unit] at h
    exact h.symm.trans ((Category.comp_id _).trans (Category.comp_id _).symm)
  haveI : (((whiskeringRight Cᵒᵖ A B).obj U ⋙ Φ.op.lan).obj F).IsLeftKanExtension (Φ.op.lanUnit.app (F ⋙ U)) :=
    inferInstanceAs ((Φ.op.lan.obj (F ⋙ U)).IsLeftKanExtension _)
  exact (isLeftKanExtension_iff_isIso (θ.app F) (Φ.op.lanUnit.app (F ⋙ U)) _ comm).mp
    (PreservesLeftKanExtension.preserves _ _)

end Lan


section VComp

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄] [Category C₅]
  [Category C₆] {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} {L' : C₃ ⥤ C₅} {R'' : C₄ ⥤ C₆}
  {B'' : C₅ ⥤ C₆}

theorem isIso_vComp (w : TwoSquare T L R B) (w' : TwoSquare B L' R'' B'') [IsIso w.natTrans] [IsIso w'.natTrans] :
    IsIso (w ≫ᵥ w').natTrans := by
  dsimp only [TwoSquare.vComp]
  infer_instance

theorem vComp_app (w : TwoSquare T L R B) (w' : TwoSquare B L' R'' B'') (X : C₁) :
    (w ≫ᵥ w').natTrans.app X = R''.map (w.natTrans.app X) ≫ w'.natTrans.app (L.obj X) := by
  simp [TwoSquare.vComp]

end VComp

section Main

variable {C : Type*} [Category C] {D : Type*} [Category D] (Φ : C ⥤ D) (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) [Φ.IsContinuous J K] {A : Type*} [Category A] {B : Type*} [Category B] (U : A ⥤ B)
  [J.HasSheafCompose U] [K.HasSheafCompose U]

/-- The identity square: restriction along `Φ` commutes with `sheafCompose U`. -/
def sqU : TwoSquare (Φ.sheafPushforwardContinuous A J K) (sheafCompose K U) (sheafCompose J U)
    (Φ.sheafPushforwardContinuous B J K) :=
  TwoSquare.mk _ _ _ _ { app := fun _ => 𝟙 _, naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

variable [HasWeakSheafify J A] [HasWeakSheafify J B] [HasWeakSheafify K A] [HasWeakSheafify K B]
  [J.PreservesSheafification U] [K.PreservesSheafification U]
  [∀ F : Cᵒᵖ ⥤ A, Φ.op.HasLeftKanExtension F] [∀ F : Cᵒᵖ ⥤ B, Φ.op.HasLeftKanExtension F]
  [∀ F : Cᵒᵖ ⥤ A, U.PreservesLeftKanExtension F Φ.op]

/-- **Pullback of sheaves commutes with `sheafCompose U`**: the mate of `sqU` along any left adjoints of the two
restrictions is an isomorphism, when `U` preserves sheafification (both sites) and left Kan extensions along `Φ.op`. -/
theorem isIso_mate_sqU {LA : Sheaf J A ⥤ Sheaf K A} {LB : Sheaf J B ⥤ Sheaf K B}
    (adjA : LA ⊣ Φ.sheafPushforwardContinuous A J K) (adjB : LB ⊣ Φ.sheafPushforwardContinuous B J K) :
    IsIso ((mateEquiv adjA adjB).symm (sqU Φ J K U)).natTrans := by
  let aJA := sheafificationAdjunction J A
  let aJB := sheafificationAdjunction J B
  let aKA := sheafificationAdjunction K A
  let aKB := sheafificationAdjunction K B
  let lA := Φ.op.lanAdjunction A
  let lB := Φ.op.lanAdjunction B
  let θ := (mateEquiv adjA adjB).symm (sqU Φ J K U)
  let α := (mateEquiv aJA aJB).symm (sqSh J U)
  let β := sqU Φ J K U ≫ₕ sqSh J U
  have hP : (mateEquiv (aJA.comp adjA) (aJB.comp adjB)).symm β = α ≫ᵥ θ := by
    rw [Equiv.symm_apply_eq, mateEquiv_hcomp]
    simp only [θ, α, β, Equiv.apply_symm_apply]
  have hQ : (mateEquiv (lA.comp aKA) (lB.comp aKB)).symm (sqSh K U ≫ₕ sqLan Φ U) =
      (mateEquiv lA lB).symm (sqLan Φ U) ≫ᵥ (mateEquiv aKA aKB).symm (sqSh K U) := by
    rw [Equiv.symm_apply_eq, mateEquiv_hcomp]
    simp only [Equiv.apply_symm_apply]
  have hsq : β = (sqSh K U ≫ₕ sqLan Φ U) := by
    ext F x
    simp only [β, sqU, sqSh, sqLan, TwoSquare.hComp]
    simp
    erw [NatTrans.comp_app, Category.id_comp]
    rfl
  have iQ : IsIso ((mateEquiv (lA.comp aKA) (lB.comp aKB)).symm β).natTrans := by
    rw [hsq, hQ]
    have := isIso_mate_sqLan Φ U
    have := isIso_mate_sqSh K U aKA aKB
    exact isIso_vComp _ _
  have iQ' := isIso_mate_change₂ (lA.comp aKA) (aJB.comp adjB) (lB.comp aKB) β iQ
  have iP := isIso_mate_change₁ (aJA.comp adjA) (lA.comp aKA) (aJB.comp adjB) β iQ'
  rw [hP] at iP
  have iα : IsIso α.natTrans := isIso_mate_sqSh J U aJA aJB
  have hc : ∀ P : Cᵒᵖ ⥤ A, IsIso (θ.natTrans.app ((presheafToSheaf J A).obj P)) := fun P => by
    have h1 := NatIso.isIso_app_of_isIso (α ≫ᵥ θ).natTrans P
    rw [vComp_app] at h1
    exact IsIso.of_isIso_comp_left (LB.map (α.natTrans.app P)) _
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  exact (NatTrans.isIso_app_iff_of_iso θ.natTrans (asIso (aJA.counit.app F))).mp (hc _)

end Main

end UnivUlPull
