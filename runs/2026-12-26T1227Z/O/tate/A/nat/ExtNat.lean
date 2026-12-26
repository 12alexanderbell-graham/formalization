import Mathlib

/-!
# `Ext` transports are natural for composition on the right (run 2026-12-26T1227Z)

General tool, Mathlib only. A family of maps `φ : Ext A F n → Ext B (G F) n` built from `Ext⁰` classes of isomorphisms,
adjunctions between exact functors, equivalences and changes of the `Ext` universe commutes with composition on the
right by ANY class `e : Ext F F' m`, the class becoming `e.mapExactFunctor G`. One statement per building block:

* `chgUniv_comp`, `mapExactFunctor_chgUniv`: Mathlib's change of `Ext` universe commutes with composition and with
  `mapExactFunctor`;
* `comp_mk₀_inv_natIso`: postcomposition with `α.inv.app` of a natural isomorphism `α : G ≅ 𝟭` turns `e` into
  `e.mapExactFunctor G`;
* `mk₀_comp_comp`: precomposition with an `Ext⁰` class (every `preIso`/`extPreIso` step) leaves `e` unchanged;
* `mapExactFunctor_comp_right`: `mapExactFunctor` itself (Mathlib's `Ext.mapExactFunctor_comp`, restated).

So one lemma serves `Sheaf.H.map` (`e = mk₀ g`) and connecting maps (`e = hS.extClass`).
-/

open CategoryTheory Limits Abelian

universe w w' t

namespace ExtNat

variable {C : Type*} [Category* C] [Abelian C]

lemma chgUniv_hom [HasExt.{w} C] [HasExt.{w'} C] [HasDerivedCategory.{t} C] {X Y : C} {n : ℕ}
    (e : Ext.{w} X Y n) : (Ext.chgUniv.{w'} e).hom = e.hom :=
  Ext.homEquiv_chgUniv e

/-- **Change of `Ext` universe commutes with composition.** -/
lemma chgUniv_comp [HasExt.{w} C] [HasExt.{w'} C] {X Y Z : C} {a b c : ℕ}
    (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    Ext.chgUniv.{w'} (α.comp β h) = (Ext.chgUniv.{w'} α).comp (Ext.chgUniv.{w'} β) h := by
  let := HasDerivedCategory.standard C
  ext
  rw [Ext.comp_hom, chgUniv_hom, chgUniv_hom, chgUniv_hom, Ext.comp_hom]

variable {D : Type*} [Category* D] [Abelian D]

/-- **Change of `Ext` universe commutes with `mapExactFunctor`** (target side). -/
lemma mapExactFunctor_chgUniv (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{t} D] {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    Ext.chgUniv.{t, w'} (Ext.mapExactFunctor.{w, w'} G e) = Ext.mapExactFunctor.{w, t} G e := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  ext
  rw [chgUniv_hom, Ext.mapExactFunctor_hom, Ext.mapExactFunctor_hom]

/-- **Change of `Ext` universe commutes with `mapExactFunctor`** (source side). -/
lemma chgUniv_mapExactFunctor (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasExt.{w} C] [HasExt.{t} C] [HasExt.{w'} D] {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    Ext.mapExactFunctor.{t, w'} G (Ext.chgUniv.{t, w} e) = Ext.mapExactFunctor.{w, w'} G e := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  ext
  rw [Ext.mapExactFunctor_hom, Ext.mapExactFunctor_hom, chgUniv_hom]

/-- **Postcomposition with an isomorphism `G ≅ 𝟭`, natural**: for `α : G ≅ 𝟭` of exact functors,
`(x.comp e).comp (mk₀ (α.inv.app S')) = (x.comp (mk₀ (α.inv.app S))).comp (e.mapExactFunctor G)`. -/
lemma comp_mk₀_inv_natIso [HasExt.{w} C] (G : C ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (α : G ≅ 𝟭 C) {X S S' : C} {n m c : ℕ} (x : Ext.{w} X S n)
    (e : Ext.{w} S S' m) (h : n + m = c) :
    (x.comp e h).comp (Ext.mk₀ (α.inv.app S')) (add_zero c) =
      (x.comp (Ext.mk₀ (α.inv.app S)) (add_zero n)).comp (e.mapExactFunctor G) h := by
  have key := Ext.mapExactFunctor_comp_mk₀_natTransApp e α.inv
  rw [Ext.id_mapExactFunctor] at key
  rw [Ext.comp_assoc _ _ _ h (add_zero m) (by lia), key,
    Ext.comp_assoc _ _ _ (add_zero n) (zero_add m) (by lia)]

/-- **Precomposition with an `Ext⁰` class is natural for composition on the right** (associativity, in the form
every `extPreIso`/`preIso` step of a transport needs). -/
lemma mk₀_comp_comp [HasExt.{w} C] {X' X S S' : C} {n m c : ℕ} (a : X' ⟶ X) (x : Ext.{w} X S n)
    (e : Ext.{w} S S' m) (h : n + m = c) :
    (Ext.mk₀ a).comp (x.comp e h) (zero_add c) = ((Ext.mk₀ a).comp x (zero_add n)).comp e h :=
  (Ext.comp_assoc (Ext.mk₀ a) x e (zero_add n) h (by lia)).symm

/-- **`mapExactFunctor` along an exact functor is natural for composition on the right.** -/
lemma mapExactFunctor_comp_right (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasExt.{w} C] [HasExt.{w'} D] {X S S' : C} {n m c : ℕ} (x : Ext.{w} X S n) (e : Ext.{w} S S' m)
    (h : n + m = c) :
    ((x.comp e h).mapExactFunctor G : Ext.{w'} _ _ c) =
      (x.mapExactFunctor G : Ext.{w'} _ _ n).comp (e.mapExactFunctor G) h :=
  Ext.mapExactFunctor_comp G x e h

end ExtNat

#print axioms ExtNat.chgUniv_comp
#print axioms ExtNat.mapExactFunctor_chgUniv
#print axioms ExtNat.chgUniv_mapExactFunctor
#print axioms ExtNat.comp_mk₀_inv_natIso
