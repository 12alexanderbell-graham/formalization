import Mathlib

/-!
# Constant sheaves are determined by their generators (run 2026-12-23T1627Z, general tool, Mathlib only)

For STATE step 1(i) (O176 TateDivisorsSurface reader B: OpenAI's constant comparison `kappa` against reader B's
`constMap`). OpenAI's `InverseImage.canonical` pins its constant iso by its values on `generator M U`, the
sheafification unit of the constant presheaf; reader B's `constMap` is built with `constantSheafAdj` at a terminal
object. This module relates the two descriptions, on any site with a terminal object, for abelian-group sheaves:

* `toSheafify_const_hom_ext`: two maps out of `sheafify J (const M)` agree if they agree on every generator;
* `generator_homEquiv_symm`: the map out of the constant sheaf that `constantSheafAdj` attaches to `m : M ⟶ S(T)`
  sends the generator over `U` to `m` restricted to `U`;
* `generator_map`: the generator over `T`, restricted to `U`, is the generator over `U`.
-/

open CategoryTheory Limits Opposite

namespace ConstGen

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Maps out of the sheafified constant presheaf are determined by their values on generators. -/
lemma toSheafify_const_hom_ext (M : AddCommGrpCat.{w}) {S : Sheaf J AddCommGrpCat.{w}}
    (f₁ f₂ : (presheafToSheaf J AddCommGrpCat.{w}).obj ((Functor.const Cᵒᵖ).obj M) ⟶ S)
    (h : ∀ U : Cᵒᵖ, (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U ≫ f₁.hom.app U =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U ≫ f₂.hom.app U) : f₁ = f₂ := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ S.property
  ext U : 2
  exact h U

variable {T : C} (hT : IsTerminal T)

/-- **Generators under `constantSheafAdj`**: the map out of the constant sheaf attached to `m : M ⟶ S(T)` sends the
generator over `U` to `m` restricted along `U ⟶ T`. -/
lemma generator_homEquiv_symm (M : AddCommGrpCat.{w}) (S : Sheaf J AddCommGrpCat.{w})
    (m : M ⟶ S.obj.obj (op T)) (U : Cᵒᵖ) :
    (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U ≫
        (((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv M S).symm m).hom.app U =
      m ≫ S.obj.map (hT.from U.unop).op := by
  have key := ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _).apply_symm_apply
    (((constantPresheafAdj AddCommGrpCat.{w} hT).homEquiv _ _).symm m)
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at key
  have k2 := NatTrans.congr_app key U
  simp only [NatTrans.comp_app] at k2
  have e : ((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv M S).symm m =
      ((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ _).symm
        (((constantPresheafAdj AddCommGrpCat.{w} hT).homEquiv _ _).symm m) := by
    have h := congrArg (fun e => (e M S).symm m) (Adjunction.comp_homEquiv
      (constantPresheafAdj AddCommGrpCat.{w} hT) (sheafificationAdjunction J AddCommGrpCat.{w}))
    simp only [Equiv.symm_trans_apply] at h
    exact h
  rw [e]
  refine k2.trans ?_
  simp [constantPresheafAdj, Adjunction.homEquiv_counit]

/-- The generator over `T`, restricted to `U`, is the generator over `U`. -/
lemma generator_map (M : AddCommGrpCat.{w}) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U ≫
        (sheafify J ((Functor.const Cᵒᵖ).obj M)).map f =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app V := by
  have := (toSheafify J ((Functor.const Cᵒᵖ).obj M)).naturality f
  simp only [Functor.const_obj_map] at this
  exact this.symm

/-- **Generators under `constantSheafAdj`, forward**: `constantSheafAdj` sends a map out of the constant sheaf to its
value on the generator over `T`. -/
lemma homEquiv_generator (M : AddCommGrpCat.{w}) (S : Sheaf J AddCommGrpCat.{w})
    (f : (constantSheaf J AddCommGrpCat.{w}).obj M ⟶ S) :
    (constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv M S f =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op T) ≫ f.hom.app (op T) := by
  apply ((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv M S).symm.injective
  rw [Equiv.symm_apply_apply]
  apply toSheafify_const_hom_ext J M
  intro U
  rw [generator_homEquiv_symm J hT M S]
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (f.hom.naturality (hT.from U.unop).op).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (generator_map J M _))))).symm

end ConstGen
