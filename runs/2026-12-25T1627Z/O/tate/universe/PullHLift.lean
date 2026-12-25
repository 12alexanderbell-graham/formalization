import Readings.TateB
import Closure.UnivPullLift
import Closure.UnivKummerLift

/-!
# Reader B's `pullH` along the universe lift

Run 2026-12-25T1627Z, piece (u4), pullback part. Imports reader B's reading module (`Readings.TateB`).

* `pullExt_lift` (general, any abelian categories): a "pull" map on `Ext` (precompose a comparison `c`, apply an
  exact `P`, postcompose `φ`) moves along exact functors `G`, `H` with `θ : G ⋙ P' ≅ P ⋙ H`
  (Mathlib's `comp_mapExactFunctor`, `mapExactFunctor_comp_mk₀_natTransApp`);
* `extEquivLift_apply`: `UnivEtaleSheaf.extEquivLift` is `Ext.mapExactFunctor (liftSh Y₀)`;
* `pullLiftB g`: reader B's `pull (L.map g) ∘ liftSh ≅ liftSh ∘ pull g` (`UnivPullLift.pullLiftIso` at reader B's
  `siteMap`, `adj`); `hL`: `Hⁿ(Y₀, F) → Ext(ℤ_{L Y₀}, liftSh F)` (`extEquivLift`, then `liftZZ`);
* **`pullH_lift`**: `hL (pullH g φ n x)` is the same construction on the lift, `pull (L.map g)` applied to `hL x`,
  precomposed with `kappaL g` and postcomposed with `θ ≫ liftSh φ`. Open: `kappaL g = constMap (L.map g)`, which
  turns the right side into reader B's `pullH (L.map g)` itself.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Abelian FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivPullHLift

noncomputable section

section General

universe w₁ w₂ w₃ w₄

variable {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
  [Abelian C₁] [Abelian D₁] [Abelian C₂] [Abelian D₂]
  [HasExt.{w₁} C₁] [HasExt.{w₂} D₁] [HasExt.{w₃} C₂] [HasExt.{w₄} D₂]
  (P : C₁ ⥤ D₁) (P' : C₂ ⥤ D₂) (G : C₁ ⥤ C₂) (H : D₁ ⥤ D₂)
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (θ : G ⋙ P' ≅ P ⋙ H)

/-- **A "pull" map on `Ext` (precompose a comparison `c`, apply `P`, postcompose `φ`) moves along exact functors
`G`, `H` that commute with `P`, `P'` up to `θ`.** -/
theorem pullExt_lift {X Y : C₁} {Z W : D₁} {n : ℕ} (x : Ext.{w₁} X Y n) (c : Z ⟶ P.obj X) (φ : P.obj Y ⟶ W) :
    (((Ext.mk₀ c).comp (x.mapExactFunctor P) (zero_add n)).comp (Ext.mk₀ φ) (add_zero n)).mapExactFunctor H =
      ((Ext.mk₀ (H.map c ≫ θ.inv.app X)).comp ((x.mapExactFunctor G).mapExactFunctor P') (zero_add n)).comp
        (Ext.mk₀ (θ.hom.app Y ≫ H.map φ)) (add_zero n) := by
  have h1 : x.mapExactFunctor (G ⋙ P') = (x.mapExactFunctor G).mapExactFunctor P' := Ext.comp_mapExactFunctor x G P'
  have h2 : x.mapExactFunctor (P ⋙ H) = (x.mapExactFunctor P).mapExactFunctor H := Ext.comp_mapExactFunctor x P H
  have hn := Ext.mapExactFunctor_comp_mk₀_natTransApp x θ.hom
  have h3 : x.mapExactFunctor (P ⋙ H) = (Ext.mk₀ (θ.inv.app X)).comp
      ((x.mapExactFunctor (G ⋙ P')).comp (Ext.mk₀ (θ.hom.app Y)) (add_zero n)) (zero_add n) := by
    rw [hn, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id_app, Ext.mk₀_id_comp]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← h2,
    h3, h1, Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀ (θ.hom.app Y) (H.map φ)]
  simp only [Ext.comp_assoc_of_third_deg_zero]

end General

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

/-- `extEquivLift` is `Ext.mapExactFunctor liftSh`. -/
theorem extEquivLift_apply (Y₀ : Scheme.{v}) (X F : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}) (n : ℕ)
    (x : Ext.{v + 1} X F n) :
    UnivEtaleSheaf.extEquivLift.{w, v} Y₀ X F n x = x.mapExactFunctor (UnivEtaleSheaf.liftSh.{w, v} Y₀) := by
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.isGrothendieckAbelianBig.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  haveI : (UnivEtaleSheaf.chain.{w, v} Y₀).functor.Additive := Functor.additive_of_preserves_binary_products _
  simp only [UnivEtaleSheaf.extEquivLift, AddEquiv.trans_apply, UnivSubUlift.extEquivUl_apply]
  exact (ExtTransport.extEquiv_apply _ n _).trans (Ext.comp_mapExactFunctor x _ _).symm

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- **Reader B's pullback commutes with the universe lift.** -/
def pullLiftB : UnivEtaleSheaf.liftSh.{w, v} Z₀ ⋙ ReaderTateB.pull (schemeLift.{w, v}.map g) ≅
    ReaderTateB.pull g ⋙ UnivEtaleSheaf.liftSh.{w, v} Y₀ :=
  UnivPullLift.pullLiftIso.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
    (UnivBaseLift.siteLift.{w, v} g) (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g))

/-- Cohomology of `Y₀` into `Ext` from the lift's `ℤ`: `extEquivLift`, then `liftZZ`. -/
def hL (Y₀ : Scheme.{v}) (F : ReaderTateB.Sh Y₀) (n : ℕ) (y : ReaderTateB.Hn Y₀ F n) :
    Ext.{max v w + 1} (ReaderTateB.ZZ (schemeLift.{w, v}.obj Y₀)) ((UnivEtaleSheaf.liftSh.{w, v} Y₀).obj F) n :=
  (Ext.mk₀ (UnivConstLift.liftZZ.{w, v} Y₀).inv).comp (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ n y) (zero_add n)

/-- The comparison `ℤ_{L Y₀} → pull (L.map g) ℤ_{L Z₀}` induced by reader B's `constMap g` along the lift. -/
def kappaL : ReaderTateB.ZZ (schemeLift.{w, v}.obj Y₀) ⟶
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).obj (ReaderTateB.ZZ (schemeLift.{w, v}.obj Z₀)) :=
  (UnivConstLift.liftZZ.{w, v} Y₀).inv ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.constMap g) ≫
    (pullLiftB.{w, v} g).inv.app (ReaderTateB.ZZ Z₀) ≫
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).map (UnivConstLift.liftZZ.{w, v} Z₀).hom

/-- **Reader B's `pullH g φ` along the universe lift.** -/
theorem pullH_lift {G : ReaderTateB.Sh Z₀} {F : ReaderTateB.Sh Y₀} (φ : (ReaderTateB.pull g).obj G ⟶ F) (n : ℕ)
    (x : ReaderTateB.Hn Z₀ G n) :
    hL.{w, v} Y₀ F n (ReaderTateB.pullH g φ n x) =
      ((Ext.mk₀ (kappaL.{w, v} g)).comp ((hL.{w, v} Z₀ G n x).mapExactFunctor
          (ReaderTateB.pull (schemeLift.{w, v}.map g))) (zero_add n)).comp
        (Ext.mk₀ ((pullLiftB.{w, v} g).hom.app G ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map φ)) (add_zero n) := by
  have key := pullExt_lift (ReaderTateB.pull g) (ReaderTateB.pull (schemeLift.{w, v}.map g))
    (UnivEtaleSheaf.liftSh.{w, v} Z₀) (UnivEtaleSheaf.liftSh.{w, v} Y₀) (pullLiftB.{w, v} g) x
    (ReaderTateB.constMap g) φ
  have e1 : ReaderTateB.pullH g φ n x = ((Ext.mk₀ (ReaderTateB.constMap g)).comp
      (x.mapExactFunctor (ReaderTateB.pull g)) (zero_add n)).comp (Ext.mk₀ φ) (add_zero n) := rfl
  simp only [hL, kappaL]
  rw [e1, extEquivLift_apply, key, extEquivLift_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, Category.assoc]
  simp only [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end

end UnivPullHLift
