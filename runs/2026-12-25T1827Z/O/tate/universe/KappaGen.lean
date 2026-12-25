import Mathlib

/-!
# A comparison of constant sheaves moves along a pull square (general tool)

Run 2026-12-25T1827Z, piece (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only, stated over
VARIABLE categories (annex LIV note of run 2026-12-25T1627Z: on the concrete sheaf categories such rewrites time out).

Setting: "constant" adjunctions `c ⊣ Γ` on four categories (`Sh Z`, `Sh Y`, `Sh Z'`, `Sh Y'`), pullback adjunctions
`L₁ ⊣ R₁`, `L₂ ⊣ R₂`, natural maps `τ : R ⋙ Γ_Z ⟶ Γ_Y` (sections of a pushforward at the image of the terminal object,
restricted to the terminal object), and functors `G`, `H`, `U` (the universe lift on both sites and on the values)
with section comparisons `σ : Γ ⋙ U ⟶ G ⋙ Γ'` and a push square `β : R₁ ⋙ G ⟶ H ⋙ R₂`.

* `cmap aZ aY adj τ a : c_Y a ⟶ L (c_Z a)`: the comparison of constant objects, in exactly the shape of reader B's
  `ReaderTateB.constMap` (the adjoint of the image of `1` under the unit of `L ⊣ R`, restricted);
* **`cmap_lift`**: if `ℓ_Z`, `ℓ_Y` (identifications of the lifted constant objects with the constant objects of the
  lift) have section `σ(1)`, and `β` is compatible with `τ` and `σ`, then
  `ℓ_Y⁻¹ ≫ H (cmap₁) ≫ α⁻¹ ≫ L₂ ℓ_Z = cmap₂`, where `α` is the mate of `β` (assumed invertible).
-/

open CategoryTheory TwoSquare

namespace UnivKappa

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {A₁ : Type u₁} {A₂ : Type u₂} {C₁ : Type u₃} {D₁ : Type u₄} {C₂ : Type u₅} {D₂ : Type u₆}
  [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} C₁] [Category.{v₄} D₁] [Category.{v₅} C₂]
  [Category.{v₆} D₂]

section Cmap

variable {A : Type u₁} {C : Type u₃} {D : Type u₄} [Category.{v₁} A] [Category.{v₃} C] [Category.{v₄} D]
  {cz : A ⥤ C} {Γz : C ⥤ A} {cy : A ⥤ D} {Γy : D ⥤ A} {L : C ⥤ D} {R : D ⥤ C}

/-- The comparison `c_Y a ⟶ L (c_Z a)`: the adjoint (for `c_Y ⊣ Γ_Y`) of `a ⟶ Γ_Z (R (L (c_Z a))) ⟶ Γ_Y (L (c_Z a))`,
the first map the adjoint of the unit of `L ⊣ R`. -/
def cmap (aZ : cz ⊣ Γz) (aY : cy ⊣ Γy) (adj : L ⊣ R) (τ : R ⋙ Γz ⟶ Γy) (a : A) : cy.obj a ⟶ L.obj (cz.obj a) :=
  (aY.homEquiv _ _).symm (aZ.homEquiv _ _ (adj.unit.app (cz.obj a)) ≫ τ.app (L.obj (cz.obj a)))

theorem homEquiv_cmap (aZ : cz ⊣ Γz) (aY : cy ⊣ Γy) (adj : L ⊣ R) (τ : R ⋙ Γz ⟶ Γy) (a : A) :
    aY.homEquiv _ _ (cmap aZ aY adj τ a) = aZ.homEquiv _ _ (adj.unit.app (cz.obj a)) ≫ τ.app (L.obj (cz.obj a)) :=
  Equiv.apply_symm_apply _ _

end Cmap

variable {cz : A₁ ⥤ C₁} {Γz : C₁ ⥤ A₁} (aZ : cz ⊣ Γz) {cy : A₁ ⥤ D₁} {Γy : D₁ ⥤ A₁} (aY : cy ⊣ Γy)
  {cz' : A₂ ⥤ C₂} {Γz' : C₂ ⥤ A₂} (aZ' : cz' ⊣ Γz') {cy' : A₂ ⥤ D₂} {Γy' : D₂ ⥤ A₂} (aY' : cy' ⊣ Γy')
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} (adj₁ : L₁ ⊣ R₁) {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
  (τ₁ : R₁ ⋙ Γz ⟶ Γy) (τ₂ : R₂ ⋙ Γz' ⟶ Γy')
  {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} {U : A₁ ⥤ A₂}
  (σz : Γz ⋙ U ⟶ G ⋙ Γz') (σy : Γy ⋙ U ⟶ H ⋙ Γy') (β : TwoSquare R₁ H G R₂)

/-- **The comparison of constant objects moves along a pull square.** -/
theorem cmap_lift [IsIso ((mateEquiv adj₁ adj₂).symm β).natTrans] (a : A₁) (a' : A₂) (u : U.obj a ≅ a')
    (ℓz : G.obj (cz.obj a) ≅ cz'.obj a') (ℓy : H.obj (cy.obj a) ≅ cy'.obj a')
    (hz : aZ'.homEquiv _ _ ℓz.inv = u.inv ≫ U.map (aZ.unit.app a) ≫ σz.app (cz.obj a))
    (hy : aY'.homEquiv _ _ ℓy.inv = u.inv ≫ U.map (aY.unit.app a) ≫ σy.app (cy.obj a))
    (hB : ∀ P : D₁, σz.app (R₁.obj P) ≫ Γz'.map (β.natTrans.app P) ≫ τ₂.app (H.obj P) =
      U.map (τ₁.app P) ≫ σy.app P) :
    ℓy.inv ≫ H.map (cmap aZ aY adj₁ τ₁ a) ≫ (asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫
      L₂.map ℓz.hom = cmap aZ' aY' adj₂ τ₂ a' := by
  apply (aY'.homEquiv _ _).injective
  rw [homEquiv_cmap, aY'.homEquiv_naturality_right, hy]
  -- move the unit of `c_Y ⊣ Γ_Y` through `σy` and `H (cmap₁)`
  have n1 : σy.app (cy.obj a) ≫ Γy'.map (H.map (cmap aZ aY adj₁ τ₁ a) ≫
      (asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) =
      U.map (Γy.map (cmap aZ aY adj₁ τ₁ a)) ≫ σy.app (L₁.obj (cz.obj a)) ≫
        Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (σy.naturality (cmap aZ aY adj₁ τ₁ a)).symm
  have n2 : U.map (aY.unit.app a) ≫ U.map (Γy.map (cmap aZ aY adj₁ τ₁ a)) =
      U.map (aZ.homEquiv _ _ (adj₁.unit.app (cz.obj a))) ≫ U.map (τ₁.app (L₁.obj (cz.obj a))) := by
    rw [← U.map_comp, ← U.map_comp]
    congr 1
    rw [← homEquiv_cmap aZ aY adj₁ τ₁ a, Adjunction.homEquiv_unit]
  -- the compatibility of `β` with `τ` and `σ`
  have n3 := hB (L₁.obj (cz.obj a))
  -- move the unit of `c_Z ⊣ Γ_Z` through `σz`
  have n4 : U.map (aZ.homEquiv _ _ (adj₁.unit.app (cz.obj a))) ≫ σz.app (R₁.obj (L₁.obj (cz.obj a))) =
      U.map (aZ.unit.app a) ≫ σz.app (cz.obj a) ≫ Γz'.map (G.map (adj₁.unit.app (cz.obj a))) := by
    rw [Adjunction.homEquiv_unit, U.map_comp, Category.assoc]
    congr 1
    exact σz.naturality (adj₁.unit.app (cz.obj a))
  -- the unit of the pullbacks through the mate
  have n5 : G.map (adj₁.unit.app (cz.obj a)) ≫ β.natTrans.app (L₁.obj (cz.obj a)) =
      adj₂.unit.app (G.obj (cz.obj a)) ≫ R₂.map (((mateEquiv adj₁ adj₂).symm β).natTrans.app (cz.obj a)) := unit_mateEquiv_symm adj₁ adj₂ β (cz.obj a)
  -- `τ₂` is natural
  have n6 : Γz'.map (R₂.map (((mateEquiv adj₁ adj₂).symm β).natTrans.app (cz.obj a))) ≫ τ₂.app (H.obj (L₁.obj (cz.obj a))) ≫
      Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) =
      Γz'.map (R₂.map (L₂.map ℓz.hom)) ≫ τ₂.app (L₂.obj (cz'.obj a')) := by
    have h := τ₂.naturality ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom)
    have e : ((mateEquiv adj₁ adj₂).symm β).natTrans.app (cz.obj a) ≫ (asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom = L₂.map ℓz.hom := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ L₂.map ℓz.hom) (Iso.hom_inv_id_app (asIso ((mateEquiv adj₁ adj₂).symm β).natTrans) (cz.obj a))).trans (Category.id_comp _)
    erw [← h]; rw [Functor.comp_map, ← Category.assoc, ← Γz'.map_comp, ← R₂.map_comp, e]
  have n7 : aZ'.unit.app a' ≫ Γz'.map ℓz.inv = u.inv ≫ U.map (aZ.unit.app a) ≫ σz.app (cz.obj a) := by
    exact (aZ'.homEquiv_unit _ _ ℓz.inv).symm.trans hz
  have n8 : adj₂.unit.app (G.obj (cz.obj a)) ≫ R₂.map (L₂.map ℓz.hom) = ℓz.hom ≫ adj₂.unit.app (cz'.obj a') :=
    (adj₂.unit.naturality ℓz.hom).symm
  -- assemble
  calc (u.inv ≫ U.map (aY.unit.app a) ≫ σy.app (cy.obj a)) ≫
        Γy'.map (H.map (cmap aZ aY adj₁ τ₁ a) ≫ (asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom)
      = u.inv ≫ U.map (aY.unit.app a) ≫ U.map (Γy.map (cmap aZ aY adj₁ τ₁ a)) ≫ σy.app (L₁.obj (cz.obj a)) ≫
          Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) := by
        simp only [Category.assoc]; rw [n1]
    _ = u.inv ≫ U.map (aZ.homEquiv _ _ (adj₁.unit.app (cz.obj a))) ≫ U.map (τ₁.app (L₁.obj (cz.obj a))) ≫ σy.app (L₁.obj (cz.obj a)) ≫
          Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) := by
        erw [reassoc_of% n2]; rfl
    _ = u.inv ≫ U.map (aZ.homEquiv _ _ (adj₁.unit.app (cz.obj a))) ≫ σz.app (R₁.obj (L₁.obj (cz.obj a))) ≫
          Γz'.map (β.natTrans.app (L₁.obj (cz.obj a))) ≫ τ₂.app (H.obj (L₁.obj (cz.obj a))) ≫
            Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) := by
        rw [← reassoc_of% n3]
    _ = u.inv ≫ U.map (aZ.unit.app a) ≫ σz.app (cz.obj a) ≫ Γz'.map (G.map (adj₁.unit.app (cz.obj a)) ≫
          β.natTrans.app (L₁.obj (cz.obj a))) ≫ τ₂.app (H.obj (L₁.obj (cz.obj a))) ≫
            Γy'.map ((asIso ((mateEquiv adj₁ adj₂).symm β).natTrans).inv.app (cz.obj a) ≫ L₂.map ℓz.hom) := by
        erw [reassoc_of% n4]; simp only [Functor.map_comp, Category.assoc]
    _ = u.inv ≫ U.map (aZ.unit.app a) ≫ σz.app (cz.obj a) ≫ Γz'.map (adj₂.unit.app (G.obj (cz.obj a))) ≫
          Γz'.map (R₂.map (L₂.map ℓz.hom)) ≫ τ₂.app (L₂.obj (cz'.obj a')) := by
        rw [n5, Functor.map_comp, Category.assoc, n6]
    _ = (aZ'.unit.app a' ≫ Γz'.map ℓz.inv) ≫ Γz'.map (ℓz.hom ≫ adj₂.unit.app (cz'.obj a')) ≫
          τ₂.app (L₂.obj (cz'.obj a')) := by
        rw [n7, ← n8]; simp only [Functor.map_comp, Category.assoc]
    _ = aZ'.homEquiv _ _ (adj₂.unit.app (cz'.obj a')) ≫ τ₂.app (L₂.obj (cz'.obj a')) := by
        rw [Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]; simp only [Category.assoc]

section Const

open Limits Opposite

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) {D : Type u₂} [Category.{v₂} D]
  {B : Type u₃} [Category.{v₃} B] (U : D ⥤ B) [HasWeakSheafify J D] [HasWeakSheafify J B]
  [J.PreservesSheafification U] [J.HasSheafCompose U] {T : C} (hT : IsTerminal T)

/-- Sections commute with `sheafCompose U` (the identity square). -/
def secSq : TwoSquare ((sheafSections J D).obj (op T)) (sheafCompose J U) U ((sheafSections J B).obj (op T)) :=
  TwoSquare.mk _ _ _ _
    { app := fun _ => 𝟙 _, naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- **Mathlib's `constantCommuteCompose` is the mate of the identity square of sections** (through Mathlib's
`constantSheafAdj_counit_w`). -/
theorem mate_constantCommuteCompose_inv :
    mateEquiv (constantSheafAdj J D hT) (constantSheafAdj J B hT)
      (TwoSquare.mk _ _ _ _ (constantCommuteCompose J U).inv) = secSq J U := by
  ext F
  have hw := constantSheafAdj_counit_w J U F hT
  have hw' : (constantSheafAdj J B hT).counit.app ((sheafCompose J U).obj F) =
      (constantCommuteCompose J U).inv.app (F.obj.obj (op T)) ≫
        (sheafCompose J U).map ((constantSheafAdj J D hT).counit.app F) := by
    refine Eq.trans ?_ (congrArg (fun k => (constantCommuteCompose J U).inv.app (F.obj.obj (op T)) ≫ k) hw)
    exact ((constantCommuteCompose J U).inv_hom_id_app_assoc _ _).symm
  refine ((constantSheafAdj J B hT).homEquiv (U.obj (F.obj.obj (op T))) ((sheafCompose J U).obj F)).symm.injective ?_
  simp only [Adjunction.homEquiv_counit]
  have hc := mateEquiv_counit (constantSheafAdj J D hT) (constantSheafAdj J B hT)
    (TwoSquare.mk _ _ _ _ (constantCommuteCompose J U).inv) F
  refine hc.trans (hw'.symm.trans ?_)
  change _ = (constantSheaf J B).map (𝟙 _) ≫ _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- So the constant sheaf commutes with `sheafCompose U` through the mate of the identity square of sections. -/
instance isIso_mate_secSq :
    IsIso ((mateEquiv (constantSheafAdj J D hT) (constantSheafAdj J B hT)).symm (secSq J U)).natTrans := by
  rw [← mate_constantCommuteCompose_inv J U hT, Equiv.symm_apply_apply]
  exact inferInstanceAs (IsIso (constantCommuteCompose J U).inv)

end Const

section VComp

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {E : Type u₅} {F : Type u₆}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D] [Category.{v₅} E] [Category.{v₆} F]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
  {G₁ : A ⥤ C} {H₁ : B ⥤ D} {G₂ : C ⥤ E} {H₂ : D ⥤ F}

/-- The inverse mate of a vertical composite is the horizontal composite of the inverse mates. -/
theorem mateEquiv_symm_vcomp (α : TwoSquare R₁ H₁ G₁ R₂) (β : TwoSquare R₂ H₂ G₂ R₃) :
    (mateEquiv adj₁ adj₃).symm (α ≫ᵥ β) = (mateEquiv adj₁ adj₂).symm α ≫ₕ (mateEquiv adj₂ adj₃).symm β := by
  rw [Equiv.symm_apply_eq, mateEquiv_vcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem isIso_hComp' {G₁ : A ⥤ C} {G₂ : C ⥤ E} (w : TwoSquare G₁ L₁ L₂ H₁) (w' : TwoSquare G₂ L₂ L₃ H₂)
    [IsIso w.natTrans] [IsIso w'.natTrans] : IsIso (w ≫ₕ w').natTrans := by
  dsimp only [TwoSquare.hComp]
  infer_instance

end VComp

section Chain

variable {CY : Type u₁} {CZ : Type u₂} {DY : Type u₃} {DZ : Type u₄} {A : Type u₅}
  [Category.{v₁} CY] [Category.{v₂} CZ] [Category.{v₃} DY] [Category.{v₄} DZ] [Category.{v₅} A]
  {FY : CY ⥤ DY} {RY : DY ⥤ CY} {FZ : CZ ⥤ DZ} {RZ : DZ ⥤ CZ} (adjY : FY ⊣ RY) (adjZ : FZ ⊣ RZ)
  {GY : CY ⥤ A} {GZ : CZ ⥤ A} {GY' : DY ⥤ A} {GZ' : DZ ⥤ A} {pB : CY ⥤ CZ} {pL : DY ⥤ DZ}
  (αY : TwoSquare RY GY' GY (𝟭 A)) (αZ : TwoSquare RZ GZ' GZ (𝟭 A))
  (inv : TwoSquare RY pL pB RZ) (τw : pB ⋙ GZ ⟶ GY) (τL : pL ⋙ GZ' ⟶ GY')

/-- The section comparison of an adjunction, the mate of its inverse form, at an object. -/
theorem mate_id_app (c : CY) :
    ((mateEquiv adjY Adjunction.id).symm αY).natTrans.app c = GY.map (adjY.unit.app c) ≫ αY.natTrans.app (FY.obj c) := by
  have h := unit_mateEquiv_symm adjY Adjunction.id αY c
  simp only [Adjunction.id, Functor.id_map, Functor.id_obj] at h
  exact (h.trans (Category.id_comp _)).symm

/-- **The push square of the chain is compatible with the section comparisons**, given the same in inverse form. -/
theorem sections_pushSq
    (h : ∀ M : DY, GZ.map (inv.natTrans.app M) ≫ αZ.natTrans.app (pL.obj M) ≫ τL.app M =
      τw.app (RY.obj M) ≫ αY.natTrans.app M) (P : CY) :
    ((mateEquiv adjZ Adjunction.id).symm αZ).natTrans.app (pB.obj P) ≫
        GZ'.map (((mateEquiv adjY adjZ).symm inv).natTrans.app P) ≫ τL.app (FY.obj P) =
      τw.app P ≫ ((mateEquiv adjY Adjunction.id).symm αY).natTrans.app P := by
  rw [mate_id_app, mate_id_app]
  have n1 := αZ.natTrans.naturality (((mateEquiv adjY adjZ).symm inv).natTrans.app P)
  simp only [Functor.comp_map, Functor.id_map] at n1
  have n2 := unit_mateEquiv_symm adjY adjZ inv P
  have n3 := τw.naturality (adjY.unit.app P)
  simp only [Functor.comp_map] at n3
  calc (GZ.map (adjZ.unit.app (pB.obj P)) ≫ αZ.natTrans.app (FZ.obj (pB.obj P))) ≫
        GZ'.map (((mateEquiv adjY adjZ).symm inv).natTrans.app P) ≫ τL.app (FY.obj P)
      = GZ.map (adjZ.unit.app (pB.obj P) ≫ RZ.map (((mateEquiv adjY adjZ).symm inv).natTrans.app P)) ≫
          αZ.natTrans.app (pL.obj (FY.obj P)) ≫ τL.app (FY.obj P) := by
        rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% n1]
    _ = GZ.map (pB.map (adjY.unit.app P)) ≫ GZ.map (inv.natTrans.app (FY.obj P)) ≫
          αZ.natTrans.app (pL.obj (FY.obj P)) ≫ τL.app (FY.obj P) := by
        erw [← n2]; rw [Functor.map_comp, Category.assoc]
    _ = GZ.map (pB.map (adjY.unit.app P)) ≫ τw.app (RY.obj (FY.obj P)) ≫ αY.natTrans.app (FY.obj P) := by
        rw [h]
    _ = τw.app P ≫ GY.map (adjY.unit.app P) ≫ αY.natTrans.app (FY.obj P) := by
        rw [reassoc_of% n3]

end Chain

end UnivKappa
