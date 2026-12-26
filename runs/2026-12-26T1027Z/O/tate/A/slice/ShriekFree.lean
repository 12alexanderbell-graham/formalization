import Closure.SliceShriek

/-!
# `Ext` from a free sheaf on a representable is cohomology of the slice (run 2026-12-26T1027Z)

A general tool, Mathlib plus `Closure.SliceShriek`. Piece (a2) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, second
half. For a site `(C, J)`, `U : C` and an abelian sheaf `F`:

* `isoOfHomEquiv`: two objects with natural bijections `(X ⟶ F) ≃ Φ F`, `(Y ⟶ F) ≃ Φ F` are isomorphic (the
  corepresentability argument, with `Φ` in any universe);
* **`shriekConstIso`**: `jShriek (constant sheaf M on J.over U) ≅ Sheaf.freeYoneda J U M` (both corepresent
  `F ↦ (M ⟶ F(U))`);
* **`extFreeYonedaEquiv`**: `Ext (Sheaf.freeYoneda J U (ULift ℤ)) F n ≃+ Sheaf.H (F.over U) n`, the cohomology
  of the slice `J.over U` (Mathlib's TODO in `Sites/SheafCohomology/Basic.lean`, in the `freeYoneda` form).
-/

open CategoryTheory Limits Opposite Abelian

universe t w' w v u u'

set_option backward.isDefEq.respectTransparency false

namespace SliceShriek

noncomputable section

section Corep

variable {D : Type*} [Category* D] (Φ : D ⥤ Type t)

/-- A natural bijection `(X ⟶ F) ≃ Φ F`. -/
structure HomEquiv (X : D) where
  e : ∀ F : D, (X ⟶ F) ≃ Φ.obj F
  nat : ∀ {F G : D} (f : F ⟶ G) (a : X ⟶ F), e G (a ≫ f) = Φ.map f (e F a)

variable {Φ}

/-- **Two objects corepresenting the same functor are isomorphic.** -/
def isoOfHomEquiv {X Y : D} (eX : HomEquiv Φ X) (eY : HomEquiv Φ Y) : X ≅ Y where
  hom := (eX.e Y).symm (eY.e Y (𝟙 Y))
  inv := (eY.e X).symm (eX.e X (𝟙 X))
  hom_inv_id := by
    apply (eX.e X).injective
    rw [eX.nat, Equiv.apply_symm_apply, ← eY.nat, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (eY.e Y).injective
    rw [eY.nat, Equiv.apply_symm_apply, ← eX.nat, Category.id_comp, Equiv.apply_symm_apply]

/-- Transport of a natural bijection along a natural bijection of the other side. -/
def HomEquiv.ofEquiv {X : D} {Ψ : D ⥤ Type t} (h : HomEquiv Φ X) (k : ∀ F, Φ.obj F ≃ Ψ.obj F)
    (hk : ∀ {F G : D} (f : F ⟶ G) (x : Φ.obj F), k G (Φ.map f x) = Ψ.map f (k F x)) : HomEquiv Ψ X where
  e F := (h.e F).trans (k F)
  nat f a := by simp [h.nat, hk]

end Corep

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A : Type u'} [Category.{w} A]

/-- `F ↦ (M ⟶ F(X))`. -/
abbrev secHom (X : C) (M : A) : Sheaf J A ⥤ Type w := (sheafSections J A).obj (op X) ⋙ coyoneda.obj (op M)

/-- `Sheaf.freeYoneda J X M` corepresents `F ↦ (M ⟶ F(X))`. -/
def freeYonedaHomEquiv [HasCoproducts.{v} A] [HasWeakSheafify J A] (X : C) (M : A) :
    HomEquiv (secHom J X M) (Sheaf.freeYoneda J X M) where
  e F := Sheaf.freeYonedaHomEquiv
  nat {F G} f a := by
    change Presheaf.freeYonedaHomEquiv ((sheafificationAdjunction J A).homEquiv _ _ (a ≫ f)) =
      Presheaf.freeYonedaHomEquiv ((sheafificationAdjunction J A).homEquiv _ _ a) ≫ f.hom.app (op X)
    rw [Adjunction.homEquiv_naturality_right]
    exact Presheaf.freeYonedaHomEquiv_comp _ _

/-- The constant sheaf corepresents sections at a terminal object. -/
def constHomEquiv [HasWeakSheafify J A] {T : C} (hT : IsTerminal T) (M : A) :
    HomEquiv (secHom J T M) ((constantSheaf J A).obj M) where
  e F := (constantSheafAdj J A hT).homEquiv M F
  nat f a := Adjunction.homEquiv_naturality_right _ _ _

variable (U : C) (A) [HasCoproducts.{v} A] [HasWeakSheafify J A] [HasWeakSheafify (J.over U) A]

/-- `jShriek X` corepresents what `X` does, read through the restriction. -/
def shriekHomEquiv {X : Sheaf (J.over U) A} {T : Over U} {M : A} (h : HomEquiv (secHom (J.over U) T M) X) :
    HomEquiv (secHom J T.left M) ((jShriek U J A).obj X) where
  e F := ((jAdj U J A).homEquiv X F).trans (h.e ((J.overPullback A U).obj F))
  nat {F G} f a := by
    change h.e _ ((jAdj U J A).homEquiv X G (a ≫ f)) = _
    rw [Adjunction.homEquiv_naturality_right, h.nat]
    rfl

/-- **`jShriek` of the constant sheaf `M` on the slice is the free sheaf `freeYoneda J U M`.** -/
def shriekConstIso (M : A) :
    (jShriek U J A).obj ((constantSheaf (J.over U) A).obj M) ≅ Sheaf.freeYoneda J U M :=
  isoOfHomEquiv (shriekHomEquiv J A U (constHomEquiv (J.over U) Over.mkIdTerminal M)) (freeYonedaHomEquiv J U M)

/-- Precomposition with (the `Ext⁰` class of) an isomorphism in the first argument. -/
def extPreIso {B : Type*} [Category* B] [Abelian B] [HasExt.{w'} B] {X X' Y : B} (i : X ≅ X') (n : ℕ) :
    Ext.{w'} X' Y n ≃+ Ext.{w'} X Y n where
  toFun x := (Ext.mk₀ i.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ i.inv).comp x (zero_add n)
  left_inv x := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by simp), Ext.mk₀_comp_mk₀, i.inv_hom_id,
      Ext.mk₀_id_comp]
  right_inv x := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by simp), Ext.mk₀_comp_mk₀, i.hom_inv_id,
      Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ x y _

section Ext

variable [HasCoproducts.{v} AddCommGrpCat.{w}]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{w}]
  [∀ F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseRightKanExtension F]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf (J.over U) AddCommGrpCat.{w})]

/-- **`Ext` from the free sheaf on `U` is the cohomology of the slice**:
`Ext (Sheaf.freeYoneda J U (ULift ℤ)) F n ≃+ Sheaf.H (F.over U) n`. -/
def extFreeYonedaEquiv (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Ext.{w'} (Sheaf.freeYoneda J U (AddCommGrpCat.of (ULift.{w} ℤ))) F n ≃+ Sheaf.H.{w'} (F.over U) n :=
  (extPreIso (shriekConstIso J AddCommGrpCat.{w} U (AddCommGrpCat.of (ULift.{w} ℤ))) n).trans
    (extShriekEquiv U J ((constantSheaf (J.over U) AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))) F n)

end Ext

end

end SliceShriek
