import Closure.ExtSandwich

/-!
# A pullback on `Ext` with coefficient maps is functorial (run 2026-12-23T2027Z, general tool, Mathlib only)

For O176 TateDivisorsSurface reader B, piece (c)(iv): reader B's cycle classes are fixed by every `σ`, because
`conj σ ≫ fst = fst` and reader B's `pullH` is functorial. The `Ext` part is formal and stated here once, over
abstract abelian categories, as `ExtSandwich` does for transports:

`Fb : C ⥤ B`, `Fa : B ⥤ A` and `Fab : C ⥤ A` exact, `θ : Fab ≅ Fb ⋙ Fa`, coefficient maps `cb : Xb ⟶ Fb Xc`,
`ca : Xa ⟶ Fa Xb`, `cab : Xa ⟶ Fab Xc` (reader B's `constMap`) and `φb : Fb W ⟶ Wb`, `φa : Fa Wb ⟶ Wa`,
`φab : Fab W ⟶ Wa` (reader B's `gmMap`, `muMap`). If `cab ≫ θ.hom.app Xc = ca ≫ Fa.map cb` and
`θ.hom.app W ≫ Fa.map φb ≫ φa = φab`, then **`pullExt_comp`**: `pullExt Fa ca φa (pullExt Fb cb φb y) =
pullExt Fab cab φab y`.
-/

open CategoryTheory Limits Abelian

namespace ExtComp

universe w

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasExt.{w} A] [HasExt.{w} B] [HasExt.{w} C]

/-- Mapping by `Fb ⋙ Fa` is mapping by an isomorphic `Fab`, conjugated by `θ`. -/
lemma mapExactFunctor_iso (Fab : C ⥤ A) (G : C ⥤ A) [Fab.Additive] [G.Additive]
    [PreservesFiniteLimits Fab] [PreservesFiniteColimits Fab] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (θ : Fab ≅ G) {X Y : C} {n : ℕ} (y : Ext.{w} X Y n) :
    y.mapExactFunctor G = ExtSandwich.sw (θ.inv.app X) (y.mapExactFunctor Fab) (θ.hom.app Y) := by
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp y θ.hom
  simp only [ExtSandwich.sw]
  rw [h, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Ext.mk₀_id_comp]

/-- **Functoriality of the pullback with coefficient maps.** -/
theorem pullExt_comp (Fb : C ⥤ B) (Fa : B ⥤ A) (Fab : C ⥤ A)
    [Fb.Additive] [PreservesFiniteLimits Fb] [PreservesFiniteColimits Fb]
    [Fa.Additive] [PreservesFiniteLimits Fa] [PreservesFiniteColimits Fa]
    [Fab.Additive] [PreservesFiniteLimits Fab] [PreservesFiniteColimits Fab]
    (θ : Fab ≅ Fb ⋙ Fa) {Xc W : C} {Xb Wb : B} {Xa Wa : A}
    (cb : Xb ⟶ Fb.obj Xc) (ca : Xa ⟶ Fa.obj Xb) (cab : Xa ⟶ Fab.obj Xc)
    (φb : Fb.obj W ⟶ Wb) (φa : Fa.obj Wb ⟶ Wa) (φab : Fab.obj W ⟶ Wa)
    (hc : cab ≫ θ.hom.app Xc = ca ≫ Fa.map cb) (hφ : θ.hom.app W ≫ Fa.map φb ≫ φa = φab)
    {n : ℕ} (y : Ext.{w} Xc W n) :
    ExtSandwich.pullExt Fa ca φa (ExtSandwich.pullExt Fb cb φb y) = ExtSandwich.pullExt Fab cab φab y := by
  simp only [ExtSandwich.pullExt]
  rw [ExtSandwich.sw_mapExactFunctor, ExtSandwich.sw_sw, ← Ext.comp_mapExactFunctor,
    mapExactFunctor_iso Fab (Fb ⋙ Fa) θ y, ExtSandwich.sw_sw]
  have h1 : (ca ≫ Fa.map cb) ≫ θ.inv.app Xc = cab := by
    rw [← hc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  exact congrArg₂ (fun a b => ExtSandwich.sw a (y.mapExactFunctor Fab) b) h1 hφ

end ExtComp
