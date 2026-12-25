import Mathlib

/-!
# Sheafified presheaves along "change of value universe, then an equivalence onto a site with a dense subsite"
(general tool, Mathlib only)

Run 2026-12-25T2227Z, piece (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` (reader B's `gmMap`, `muMap`
along the universe lift). Run 1427Z's `UnivGmLift.liftGm` identifies `liftSh (𝔾_m)` with `𝔾_m` of the lift through
the small affine étale site, and its sections are not visible, so no statement about `gmMap` (defined by the
sheafification adjunction) can be checked against it. This file builds the identification so that its sections on the
dense subsite are its definition.

Setting (all variables): `G : C ⥤ D` continuous, cover-dense and locally full for `K`; `U : A ⥤ B` with
`J.HasSheafCompose U` and `J.PreservesSheafification U`; an equivalence `E : Sheaf J B ≌ Sheaf K B` whose inverse is
restriction along `G` (`ε`); presheaves `P` on `C` (values `A`) and `Q` on `D` (values `B`) with `θ : P ⋙ U ≅ G.op ⋙ Q`.

* `iota M : M ⟶ G^* (E M)`: the section comparison of `E` on the dense subsite;
* **`eIso : E (U_* (sheafify P)) ≅ sheafify Q`**, with **`eIso_fac`**: on the class of a section of `P`, read through
  `iota`, the hom of `eIso` is `θ` followed by the class map of `Q` (`toSheafify`);
* **`ext_lift`**: two maps out of `E (U_* (sheafify P))` agree if they agree on these classes;
* `ext_sheafify_dense`: two maps out of `sheafify Q` agree if they agree on classes of sections over `G`-objects.
-/

set_option linter.unusedSectionVars false

universe v₁ u₁ v₂ u₂ t₁ s₁ t₂ s₂

open CategoryTheory Limits Opposite Functor

namespace UnivSheafifyLift

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Type t₁} [Category.{s₁} A] {B : Type t₂} [Category.{s₂} B]
  (G : C ⥤ D) [G.IsContinuous J K]

/-- The section comparison of an equivalence whose inverse is restriction along `G`. -/
def iota (E : Sheaf J B ≌ Sheaf K B) (ε : E.inverse ≅ G.sheafPushforwardContinuous B J K) (M : Sheaf J B) :
    M ⟶ (G.sheafPushforwardContinuous B J K).obj (E.functor.obj M) :=
  E.unit.app M ≫ ε.hom.app (E.functor.obj M)

theorem iota_comp (E : Sheaf J B ≌ Sheaf K B) (ε : E.inverse ≅ G.sheafPushforwardContinuous B J K) (M : Sheaf J B)
    {N : Sheaf K B} (a : E.functor.obj M ⟶ N) :
    iota G E ε M ≫ (G.sheafPushforwardContinuous B J K).map a =
      E.toAdjunction.homEquiv _ _ a ≫ ε.hom.app N := by
  rw [Adjunction.homEquiv_unit, iota, Category.assoc, Category.assoc, ← ε.hom.naturality a]
  rfl

/-- Maps out of `E M` agree once they agree after `iota`. -/
theorem ext_iota (E : Sheaf J B ≌ Sheaf K B) (ε : E.inverse ≅ G.sheafPushforwardContinuous B J K) (M : Sheaf J B)
    {N : Sheaf K B} (a b : E.functor.obj M ⟶ N)
    (h : iota G E ε M ≫ (G.sheafPushforwardContinuous B J K).map a =
      iota G E ε M ≫ (G.sheafPushforwardContinuous B J K).map b) : a = b := by
  rw [iota_comp, iota_comp] at h
  exact (E.toAdjunction.homEquiv _ _).injective ((cancel_mono (ε.hom.app N)).1 h)

section Sheafify

variable [HasWeakSheafify J A] [HasWeakSheafify J B]
  (U : A ⥤ B) [J.HasSheafCompose U] [J.PreservesSheafification U] (P : Cᵒᵖ ⥤ A)

/-- `M = U_* (sheafify P)`. -/
abbrev MP : Sheaf J B := (sheafCompose J U).obj ((presheafToSheaf J A).obj P)

variable (J) in
/-- The class map of `P`, composed with `U`, written with target `MP` (one spelling for every statement below). -/
abbrev wr : P ⋙ U ⟶ (MP (J := J) U P).obj := whiskerRight (toSheafify J P) U

variable (J) in
/-- Mathlib's comparison `sheafify (P ⋙ U) ⟶ U_* (sheafify P)` (an isomorphism). -/
abbrev nU : (presheafToSheaf J B).obj (P ⋙ U) ⟶ MP (J := J) U P :=
  (sheafComposeNatTrans J U (sheafificationAdjunction J A) (sheafificationAdjunction J B)).app P

instance : IsIso (nU J U P) := by
  dsimp only [nU]
  infer_instance

variable (J) in
theorem nU_fac : toSheafify J (P ⋙ U) ≫ (nU J U P).hom = wr J U P := by
  have h := sheafComposeNatTrans_fac J U (sheafificationAdjunction J A) (sheafificationAdjunction J B) P
  rw [sheafificationAdjunction_unit_app, sheafificationAdjunction_unit_app] at h
  exact h

/-- Over variables: `r ≫ (n ≫ a).hom` is `(r ≫ n.hom) ≫ a.hom`. -/
theorem comp_hom_assoc {X : Cᵒᵖ ⥤ B} {M₁ M₂ N : Sheaf J B} (r : X ⟶ M₁.obj) (n : M₁ ⟶ M₂) (a : M₂ ⟶ N) :
    r ≫ (n ≫ a).hom = (r ≫ n.hom) ≫ a.hom := (Category.assoc _ _ _).symm

variable (J) in
/-- Maps out of `U_* (sheafify P)` agree once they agree on the classes of sections of `P`. -/
theorem ext_compose {N : Sheaf J B} (a b : MP (J := J) U P ⟶ N)
    (h : wr J U P ≫ a.hom = wr J U P ≫ b.hom) : a = b := by
  refine (cancel_epi (nU J U P)).1 ?_
  apply ((sheafificationAdjunction J B).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  refine (comp_hom_assoc _ _ _).trans (Eq.trans ?_ (comp_hom_assoc _ _ _).symm)
  rw [nU_fac]
  exact h

end Sheafify

section Lift

variable [HasWeakSheafify J A] [HasWeakSheafify J B] [HasWeakSheafify K B]
  (U : A ⥤ B) [J.HasSheafCompose U] [J.PreservesSheafification U]
  (E : Sheaf J B ≌ Sheaf K B) (ε : E.inverse ≅ G.sheafPushforwardContinuous B J K)
  (P : Cᵒᵖ ⥤ A) (Q : Dᵒᵖ ⥤ B) (θ : P ⋙ U ≅ G.op ⋙ Q)

/-- `N = sheafify Q`. -/
abbrev NQ : Sheaf K B := (presheafToSheaf K B).obj Q

variable (J) in
/-- The class map of `Q` on `G`-objects, with target `G^* N`. -/
abbrev cQ : G.op ⋙ Q ⟶ ((G.sheafPushforwardContinuous B J K).obj (NQ (K := K) Q)).obj :=
  whiskerLeft G.op (toSheafify K Q)

/-- Maps out of `E (U_* (sheafify P))` agree once they agree on the classes of sections of `P`, read through
`iota`. -/
theorem ext_lift {N : Sheaf K B} (a b : E.functor.obj (MP (J := J) U P) ⟶ N)
    (h : wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op a.hom =
      wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op b.hom) : a = b :=
  ext_iota G E ε _ a b (ext_compose J U P _ _ h)

/-- The map `U_* (sheafify P) ⟶ G^* (sheafify Q)`: the sheafification of `θ` followed by the class map of `Q`. -/
def tMap : MP (J := J) U P ⟶ (G.sheafPushforwardContinuous B J K).obj (NQ (K := K) Q) :=
  inv (nU J U P) ≫ ((sheafificationAdjunction J B).homEquiv (P ⋙ U)
    ((G.sheafPushforwardContinuous B J K).obj (NQ (K := K) Q))).symm (θ.hom ≫ cQ J G Q)

theorem tMap_fac : wr J U P ≫ (tMap (J := J) (K := K) G U P Q θ).hom = θ.hom ≫ cQ J G Q := by
  have h1 : toSheafify J (P ⋙ U) ≫ ((nU J U P) ≫ tMap (J := J) (K := K) G U P Q θ).hom = θ.hom ≫ cQ J G Q := by
    rw [tMap, IsIso.hom_inv_id_assoc]
    have := ((sheafificationAdjunction J B).homEquiv (P ⋙ U)
      ((G.sheafPushforwardContinuous B J K).obj (NQ (K := K) Q))).apply_symm_apply (θ.hom ≫ cQ J G Q)
    rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
    exact this
  refine Eq.trans ?_ h1
  rw [comp_hom_assoc, nU_fac]

/-- The hom of the identification. -/
def eHom : E.functor.obj (MP (J := J) U P) ⟶ NQ (K := K) Q :=
  (E.toAdjunction.homEquiv _ _).symm (tMap (J := J) (K := K) G U P Q θ ≫ ε.inv.app _)

theorem iota_eHom : iota G E ε (MP U P) ≫ (G.sheafPushforwardContinuous B J K).map (eHom G U E ε P Q θ) =
    tMap (J := J) (K := K) G U P Q θ := by
  rw [iota_comp, eHom, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- **Sections of `eHom`**: on the class of a section of `P`, read through `iota`, it is `θ` then the class map. -/
theorem eHom_fac : wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom =
    θ.hom ≫ cQ J G Q :=
  (congrArg (fun k => wr J U P ≫ k.hom) (iota_eHom G U E ε P Q θ)).trans (tMap_fac G U P Q θ)

variable [G.IsCoverDense K] [G.IsLocallyFull K]

/-- Maps out of `sheafify Q` agree once they agree on the classes of sections over `G`-objects. -/
theorem ext_sheafify_dense {N : Sheaf K B} (a b : NQ (K := K) Q ⟶ N)
    (h : cQ J G Q ≫ whiskerLeft G.op a.hom = cQ J G Q ≫ whiskerLeft G.op b.hom) : a = b := by
  apply ((sheafificationAdjunction K B).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  exact (Functor.IsCoverDense.restrictHomEquivHom (G := G)).symm.injective h

/-- The section map `θ⁻¹ ≫ wr ≫ iota` on `G`-objects. -/
abbrev betaP : G.op ⋙ Q ⟶ G.op ⋙ (E.functor.obj (MP (J := J) U P)).obj :=
  θ.inv ≫ wr J U P ≫ (iota G E ε (MP U P)).hom

/-- The inverse of the identification: on the class of a section over a `G`-object, `θ⁻¹`, the class map of `P`,
then `iota`. -/
def eInv : NQ (K := K) Q ⟶ E.functor.obj (MP (J := J) U P) :=
  ((sheafificationAdjunction K B).homEquiv _ _).symm (Functor.IsCoverDense.sheafHom (G := G) (betaP G U E ε P Q θ))

theorem eInv_fac : cQ J G Q ≫ whiskerLeft G.op (eInv G U E ε P Q θ).hom = betaP G U E ε P Q θ := by
  have := ((sheafificationAdjunction K B).homEquiv _ _).apply_symm_apply
    (Functor.IsCoverDense.sheafHom (G := G) (betaP G U E ε P Q θ))
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at this
  have h2 := congrArg (whiskerLeft G.op) this
  exact h2.trans (Functor.IsCoverDense.sheafHom_restrict_eq _)

theorem eHom_eInv : eHom G U E ε P Q θ ≫ eInv G U E ε P Q θ = 𝟙 _ := by
  refine ext_lift G U E ε P _ _ ?_
  have e1 := eHom_fac G U E ε P Q θ
  have e2 := eInv_fac G U E ε P Q θ
  have s1 : wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op (eHom G U E ε P Q θ ≫ eInv G U E ε P Q θ).hom =
      (wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom) ≫
        whiskerLeft G.op (eInv G U E ε P Q θ).hom := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.whiskerLeft_comp, Category.assoc]
    exact congrArg (wr J U P ≫ ·) (Category.assoc _ _ _).symm
  refine s1.trans ?_
  rw [e1]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (θ.hom ≫ ·) e2).trans ?_
  rw [betaP, Iso.hom_inv_id_assoc]
  simp only [ObjectProperty.FullSubcategory.id_hom]
  exact (congrArg (fun k => wr J U P ≫ k) (Category.comp_id _)).symm

theorem eInv_eHom : eInv G U E ε P Q θ ≫ eHom G U E ε P Q θ = 𝟙 _ := by
  refine ext_sheafify_dense (J := J) G Q _ _ ?_
  have e1 := eHom_fac G U E ε P Q θ
  have e2 := eInv_fac G U E ε P Q θ
  have s1 : cQ J G Q ≫ whiskerLeft G.op (eInv G U E ε P Q θ ≫ eHom G U E ε P Q θ).hom =
      (cQ J G Q ≫ whiskerLeft G.op (eInv G U E ε P Q θ).hom) ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.whiskerLeft_comp]
    exact (Category.assoc _ _ _).symm
  refine s1.trans ?_
  refine (congrArg (· ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom) e2).trans ?_
  have s2 : betaP G U E ε P Q θ ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom =
      θ.inv ≫ (wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op (eHom G U E ε P Q θ).hom) := by
    simp only [betaP, Category.assoc]
    exact congrArg (θ.inv ≫ ·) (Category.assoc _ _ _)
  refine s2.trans ?_
  refine (congrArg (θ.inv ≫ ·) e1).trans ?_
  exact (Iso.inv_hom_id_assoc θ (cQ J G Q)).trans (Category.comp_id _).symm

/-- **The identification `E (U_* (sheafify P)) ≅ sheafify Q`** (sections: `eIso_fac`). -/
def eIso : E.functor.obj (MP (J := J) U P) ≅ NQ (K := K) Q where
  hom := eHom G U E ε P Q θ
  inv := eInv G U E ε P Q θ
  hom_inv_id := eHom_eInv G U E ε P Q θ
  inv_hom_id := eInv_eHom G U E ε P Q θ

theorem eIso_fac : wr J U P ≫ (iota G E ε (MP U P)).hom ≫ whiskerLeft G.op (eIso G U E ε P Q θ).hom.hom =
    θ.hom ≫ cQ J G Q :=
  eHom_fac G U E ε P Q θ

end Lift

end

end UnivSheafifyLift
