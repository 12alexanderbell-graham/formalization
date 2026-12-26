import Closure.SliceShriekFree

/-!
# `Ext` from `ℤ[h_U]^sh` is the cohomology of the slice (run 2026-12-26T1027Z)

A general tool, Mathlib plus `Closure.SliceShriekFree`. Piece (a2) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, in
the form blind reader A (and Mathlib's `Sheaf.cohomologyPresheaf`) writes the free sheaf on `U`:
`zObj J U := (yoneda U ⋙ uliftFunctor ⋙ AddCommGrpCat.free)^sh`.

* `zHomEquiv`: `zObj J U` corepresents `F ↦ (ℤ ⟶ F(U))` (sheafification, `free ⊣ forget`, `uliftYonedaEquiv`,
  `AddCommGrpCat.coyonedaObjIsoForget`);
* `zIso : Sheaf.freeYoneda J U ℤ ≅ zObj J U`;
* **`extZEquiv`**: `Ext (zObj J U) F n ≃+ Sheaf.H (F.over U) n`.
-/

open CategoryTheory Limits Opposite Abelian

universe w' w v u

set_option backward.isDefEq.respectTransparency false

namespace SliceShriek

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The free abelian sheaf on the representable `U` (`ℤ[h_U]^sh`), with values one universe lift up. -/
abbrev zObj [HasWeakSheafify J AddCommGrpCat.{max v w}] (U : C) : Sheaf J AddCommGrpCat.{max v w} :=
  (presheafToSheaf J AddCommGrpCat.{max v w}).obj (yoneda.obj U ⋙ uliftFunctor.{w} ⋙ AddCommGrpCat.free)

/-- The abelian group `ℤ` in the universe of the values. -/
abbrev intW : AddCommGrpCat.{max v w} := AddCommGrpCat.of (ULift.{max v w} ℤ)

/-- **`ℤ[h_U]^sh` corepresents `F ↦ (ℤ ⟶ F(U))`.** -/
def zHomEquiv [HasWeakSheafify J AddCommGrpCat.{max v w}] (U : C) :
    HomEquiv (secHom J U intW.{w, v}) (zObj.{w} J U) where
  e F := ((sheafificationAdjunction J _).homEquiv (yoneda.obj U ⋙ uliftFunctor.{w} ⋙ AddCommGrpCat.free) F).trans <|
    ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj U ⋙ uliftFunctor.{w}) F.obj).trans <|
      uliftYonedaEquiv.{w}.trans (AddCommGrpCat.coyonedaObjIsoForget.app (F.obj.obj (op U))).toEquiv.symm
  nat {F G} f a := by
    simp only [Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_right]
    erw [Adjunction.homEquiv_naturality_right, uliftYonedaEquiv_comp]
    simp only [Iso.toEquiv_symm_fun]
    exact NatTrans.naturality_apply AddCommGrpCat.coyonedaObjIsoForget.inv (f.hom.app (op U)) _

/-- `Sheaf.freeYoneda J U ℤ ≅ ℤ[h_U]^sh`. -/
def zIso [HasWeakSheafify J AddCommGrpCat.{max v w}] (U : C) :
    Sheaf.freeYoneda J U intW.{w, v} ≅ zObj.{w} J U :=
  isoOfHomEquiv (freeYonedaHomEquiv J U _) (zHomEquiv J U)

section Ext

variable (U : C)
  [HasSheafify J AddCommGrpCat.{max v w}] [HasSheafify (J.over U) AddCommGrpCat.{max v w}]
  [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{max v w}]
  [∀ F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{max v w}, (Over.forget U).op.HasPointwiseRightKanExtension F]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max v w})] [HasExt.{w'} (Sheaf (J.over U) AddCommGrpCat.{max v w})]

/-- **`Ext` from `ℤ[h_U]^sh` is the cohomology of the slice**:
`Ext (zObj J U) F n ≃+ Sheaf.H (F.over U) n`. -/
def extZEquiv (F : Sheaf J AddCommGrpCat.{max v w}) (n : ℕ) :
    Ext.{w'} (zObj.{w} J U) F n ≃+ Sheaf.H.{w'} (F.over U) n :=
  (extPreIso (zIso J U) n).trans (extFreeYonedaEquiv J U F n)

end Ext

end

end SliceShriek
