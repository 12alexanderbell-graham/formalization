import Mathlib

/-!
# Naturality of a transport of cohomology in the object, reduced to one equation of unit maps
(run 2026-12-26T1427Z; general tool, Mathlib only)

Setting: an `Ext` transport `H : Ext X F n → Ext Z (B F) n` that is natural for composition on the right by every
`Ext` class (`H (x.comp e) = (H x).comp (e.mapExactFunctor B)`, for an exact functor `B`) is determined by ONE
morphism, `unitMap H := homEquiv₀ (H (mk₀ (𝟙 X))) : Z ⟶ B X`: `H x = (mk₀ (unitMap H)).comp (x.mapExactFunctor B)`
(`eq_unit`).

Consequence (`pull_nat`): for two such transports `HU` (along `BU : C ⥤ D`) and `HV` (along `BV : C ⥤ D'`), an exact
`P : D ⥤ D'`, a natural transformation `α : BU ⋙ P ⟶ BV`, a morphism `z : XV ⟶ XU` and a "constant map"
`c₀ : ZV ⟶ P.obj ZU`, the square
`HV ((mk₀ z).comp x) = ((mk₀ c₀).comp ((HU x).mapExactFunctor P)).comp (mk₀ (α.app F))`
holds for EVERY `F`, `n`, `x` as soon as it holds for the unit maps:
`c₀ ≫ P.map (unitMap HU) ≫ α.app XU = unitMap HV ≫ BV.map z`.

Use (O176 TateDivisorsSurface, blind reader A, piece a6): reader A's `pull γ` is precomposition with
`mk₀ (zFun.map γ)`, reader B's `pullH h φ` is `((mk₀ constMap).comp (pull h).mapExt _).comp (mk₀ φ)`, and
`TateANatB.hhB_comp` is the naturality hypothesis; so reader A's pullback is reader B's for every sheaf and degree
once one equation between maps out of the constant sheaf `ℤ` holds.
-/

open CategoryTheory Limits Abelian

namespace PullNat

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w'} D]

section unit

variable (B : C ⥤ D) [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
variable {X : C} {Z : D}

/-- The unit map of a transport: the image of the identity class. -/
noncomputable def unitMap (H : ∀ {F : C} {n : ℕ}, Ext.{w} X F n → Ext.{w'} Z (B.obj F) n) : Z ⟶ B.obj X :=
  Ext.homEquiv₀ (H (Ext.mk₀ (𝟙 X)))

/-- **A transport natural for composition on the right is composition with its unit map.** -/
theorem eq_unit (H : ∀ {F : C} {n : ℕ}, Ext.{w} X F n → Ext.{w'} Z (B.obj F) n)
    (hH : ∀ {F F' : C} {n m c : ℕ} (x : Ext.{w} X F n) (e : Ext.{w} F F' m) (h : n + m = c),
      H (x.comp e h) = (H x).comp (e.mapExactFunctor B) h)
    {F : C} {n : ℕ} (x : Ext.{w} X F n) :
    H x = (Ext.mk₀ (unitMap B H)).comp (x.mapExactFunctor B) (zero_add n) := by
  have h1 : H x = H ((Ext.mk₀ (𝟙 X)).comp x (zero_add n)) := by rw [Ext.mk₀_id_comp]
  rw [h1, hH, unitMap, Ext.mk₀_homEquiv₀_apply]

end unit

variable {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [HasExt.{w'} D']

/-- **Naturality in the object from one equation of unit maps.** -/
theorem pull_nat
    (BU : C ⥤ D) [BU.Additive] [PreservesFiniteLimits BU] [PreservesFiniteColimits BU]
    (BV : C ⥤ D') [BV.Additive] [PreservesFiniteLimits BV] [PreservesFiniteColimits BV]
    (P : D ⥤ D') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (α : BU ⋙ P ⟶ BV) {XU XV : C} {ZU : D} {ZV : D'} (z : XV ⟶ XU) (c₀ : ZV ⟶ P.obj ZU)
    (HU : ∀ {F : C} {n : ℕ}, Ext.{w} XU F n → Ext.{w'} ZU (BU.obj F) n)
    (hHU : ∀ {F F' : C} {n m c : ℕ} (x : Ext.{w} XU F n) (e : Ext.{w} F F' m) (h : n + m = c),
      HU (x.comp e h) = (HU x).comp (e.mapExactFunctor BU) h)
    (HV : ∀ {F : C} {n : ℕ}, Ext.{w} XV F n → Ext.{w'} ZV (BV.obj F) n)
    (hHV : ∀ {F F' : C} {n m c : ℕ} (x : Ext.{w} XV F n) (e : Ext.{w} F F' m) (h : n + m = c),
      HV (x.comp e h) = (HV x).comp (e.mapExactFunctor BV) h)
    (hc : c₀ ≫ P.map (unitMap BU HU) ≫ α.app XU = unitMap BV HV ≫ BV.map z)
    {F : C} {n : ℕ} (x : Ext.{w} XU F n) :
    HV ((Ext.mk₀ z).comp x (zero_add n)) =
      ((Ext.mk₀ c₀).comp ((HU x).mapExactFunctor P) (zero_add n)).comp (Ext.mk₀ (α.app F)) (add_zero n) := by
  rw [eq_unit BV HV hHV, eq_unit BU HU hHU x, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← Ext.comp_mapExactFunctor]
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.mk₀_comp_mk₀_assoc, Category.assoc, hc]

end PullNat

#print axioms PullNat.eq_unit
#print axioms PullNat.pull_nat
