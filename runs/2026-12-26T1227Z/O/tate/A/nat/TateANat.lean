import Closure.SliceFreeUlift
import Closure.SmallBig
import Closure.ExtTransport
import Closure.ExtNat

/-!
# The `Ext` transports of reader A's route are natural for every `Ext` class (run 2026-12-26T1227Z)

Piece (a5), second half, step (i), of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind
reader A). `TateAB.hhB f F n : HH k F n (Xo f) ≃+ ReaderTateB.Hn X (bSheaf f F) n` is a composite of ten maps; each
commutes with composition on the right by an `Ext` class, which becomes its image under the step's exact functor.
So, for every class `e : Ext F F' m` of reader A's site,

**`hhB_comp : hhB f F' c (x.comp e h) = (hhB f F n x).comp (e.mapExactFunctor (TateAGm.bFun f)) h`**,

one statement for `Sheaf.H.map` / reader A's `push` (`e = mk₀ φ`) and for connecting maps (`e = hS.extClass`);
composed in `Closure.TateANatB`. This file is a general tool (no reading imported): the steps over variables,

* `extZEquiv_comp` (Mathlib only): `SliceShriek.extZEquiv` sends `e` to `e.mapExactFunctor (J.overPullback A U)`;
* `extEquiv_comp`, `hEquiv_comp`: `ExtTransport.extEquiv` and `SheafHTransport.hEquiv` along an equivalence send `e`
  to its image under the equivalence's functor;
* `hSmallBig_comp`: `SmallBig.hSmallBig` sends `e` to `e.mapExactFunctor (SmallBig.res X)`;
* `hEquivU_symm_comp`: the inverse of `SheafHTransport.hEquivU`;
* `postIso` along the counit and the change of `Ext` universe: `ExtNat`.
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

namespace TateANat

noncomputable section

section Z

universe w' w v u₀

variable {C : Type u₀} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
  [HasSheafify J AddCommGrpCat.{max v w}] [HasSheafify (J.over U) AddCommGrpCat.{max v w}]
  [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{max v w}]
  [∀ F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{max v w}, (Over.forget U).op.HasPointwiseRightKanExtension F]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max v w})] [HasExt.{w'} (Sheaf (J.over U) AddCommGrpCat.{max v w})]

/-- **`Ext` from `ℤ[h_U]^sh` = cohomology of the slice, natural for every class on the right.** -/
lemma extZEquiv_comp {F F' : Sheaf J AddCommGrpCat.{max v w}} {n m c : ℕ}
    (x : Ext.{w'} (SliceShriek.zObj.{w} J U) F n) (e : Ext.{w'} F F' m) (h : n + m = c) :
    SliceShriek.extZEquiv J U F' c (x.comp e h) =
      (SliceShriek.extZEquiv J U F n x).comp (e.mapExactFunctor (J.overPullback AddCommGrpCat.{max v w} U)) h := by
  simp only [SliceShriek.extZEquiv, SliceShriek.extFreeYonedaEquiv, SliceShriek.extShriekEquiv,
    AddEquiv.trans_apply, SliceShriek.extPreIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ExtNat.mk₀_comp_comp _ x e h, ExtNat.mk₀_comp_comp _ _ e h, Adjunction.extEquiv_naturality_right]

end Z

section Equiv

universe w₁ w₂

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasExt.{w₁} C] [HasExt.{w₂} D]

/-- **`Ext` along an equivalence, natural for every class on the right.** -/
lemma extEquiv_comp (E : C ≌ D) {X Y Y' : C} {n m c : ℕ} (x : Ext.{w₁} X Y n) (e : Ext.{w₁} Y Y' m) (h : n + m = c) :
    haveI : E.functor.Additive := Functor.additive_of_preserves_binary_products _
    ExtTransport.extEquiv E c (x.comp e h) = (ExtTransport.extEquiv E n x).comp (e.mapExactFunctor E.functor) h := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  rw [ExtTransport.extEquiv_apply, ExtTransport.extEquiv_apply, Ext.mapExactFunctor_comp]

end Equiv

section H

universe v₁ v₂ u₁ u₂ w w'

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (E : C ≌ D)
  [E.inverse.IsDenseSubsite K J]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]

/-- **Sheaf cohomology along an equivalence of sites, natural for every class on the right.** -/
lemma hEquiv_comp {T : C} (hT : IsTerminal T) {F F' : Sheaf J AddCommGrpCat.{w}} {n m c : ℕ}
    (x : Sheaf.H.{w'} F n) (e : Ext.{w'} F F' m) (h : n + m = c) :
    haveI : (E.sheafCongr J K AddCommGrpCat.{w}).functor.Additive :=
      Functor.additive_of_preserves_binary_products _
    SheafHTransport.hEquiv J K E hT F' c (x.comp e h) =
      (SheafHTransport.hEquiv J K E hT F n x).comp
        (e.mapExactFunctor (E.sheafCongr J K AddCommGrpCat.{w}).functor) h := by
  have : (E.sheafCongr J K AddCommGrpCat.{w}).functor.Additive := Functor.additive_of_preserves_binary_products _
  simp only [SheafHTransport.hEquiv, AddEquiv.trans_apply, ExtTransport.preIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [extEquiv_comp, ExtNat.mk₀_comp_comp]

end H

section U

universe u

variable (Y : Scheme.{u})

instance : (SheafHTransport.congrU Y).functor.Additive := Functor.additive_of_preserves_binary_products _

/-- Naturality of `hEquivU` for every class on the right. -/
lemma hEquivU_comp {F F' : Sheaf (SheafHTransport.JU Y) AddCommGrpCat.{u + 1}} {n m c : ℕ}
    (x : Sheaf.H.{u + 1} F n) (e : Ext.{u + 1} F F' m) (h : n + m = c) :
    SheafHTransport.hEquivU Y F' c (x.comp e h) =
      (SheafHTransport.hEquivU Y F n x).comp (e.mapExactFunctor (SheafHTransport.congrU Y).functor) h :=
  hEquiv_comp _ _ _ _ x e h

/-- The inverse of `hEquivU`, natural for every class on the right. -/
lemma hEquivU_symm_comp {F F' : Sheaf (SheafHTransport.JU Y) AddCommGrpCat.{u + 1}} {n m c : ℕ}
    (z : Sheaf.H.{u + 1} ((SheafHTransport.congrU Y).functor.obj F) n) (e : Ext.{u + 1} F F' m) (h : n + m = c) :
    (SheafHTransport.hEquivU Y F' c).symm (z.comp (e.mapExactFunctor (SheafHTransport.congrU Y).functor) h) =
      ((SheafHTransport.hEquivU Y F n).symm z).comp e h := by
  apply (SheafHTransport.hEquivU Y F' c).injective
  rw [AddEquiv.apply_symm_apply, hEquivU_comp, AddEquiv.apply_symm_apply]

end U

section Small

universe w u

variable {X : Scheme.{u}} [HasExt.{w} (Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1})]
  [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

/-- **Big = small étale cohomology, natural for every class on the right.** -/
lemma hSmallBig_comp {G G' : Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1}} {n m c : ℕ}
    (x : Sheaf.H.{w} G n) (e : Ext.{w} G G' m) (h : n + m = c) :
    SmallBig.hSmallBig G' c (x.comp e h) =
      (SmallBig.hSmallBig G n x).comp (e.mapExactFunctor (SmallBig.res X)) h := by
  simp only [SmallBig.hSmallBig, AddEquiv.trans_apply, SliceShriek.extPreIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ExtNat.mk₀_comp_comp, Adjunction.extEquiv_naturality_right]

end Small

end

end TateANat

#print axioms TateANat.extZEquiv_comp
#print axioms TateANat.hEquiv_comp
#print axioms TateANat.hEquivU_symm_comp
#print axioms TateANat.hSmallBig_comp
