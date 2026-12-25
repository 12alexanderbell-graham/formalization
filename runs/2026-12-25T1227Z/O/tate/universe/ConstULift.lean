import Closure.UnivEtaleSheaf

/-!
# Constant sheaves along `UnivEtaleSheaf.liftSh` (general tool)

Run 2026-12-25T1227Z, first piece of (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

* `pushConst`: restriction along a dense subsite whose pushforward is an equivalence sends constant sheaves to
  constant sheaves (Mathlib's `sheafEquivSheafificationCompatibility`); `invConst`: so does its inverse;
* **`liftZZ`**: `liftSh Y₀` sends the constant sheaf `ℤ` on reader B's site of `Y₀` (`ZZ`, as in reader B's file) to the
  constant sheaf `ℤ` on reader B's site of the lift.
-/

universe w v u t s u₁ v₁ u₂ v₂

open CategoryTheory Limits AlgebraicGeometry FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

namespace UnivConstLift

noncomputable section

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsDenseSubsite J K] (A : Type t) [Category.{s} A]
  [(G.sheafPushforwardContinuous A J K).IsEquivalence] [HasWeakSheafify J A] [HasWeakSheafify K A]

/-- **Restriction along a dense subsite sends constant sheaves to constant sheaves.** -/
def pushConst (a : A) :
    (G.sheafPushforwardContinuous A J K).obj ((constantSheaf K A).obj a) ≅ (constantSheaf J A).obj a :=
  ((Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).app ((Functor.const Dᵒᵖ).obj a)).symm ≪≫
    (presheafToSheaf J A).mapIso (Iso.refl _)

/-- And its inverse. -/
def invConst (a : A) :
    (G.sheafPushforwardContinuous A J K).inv.obj ((constantSheaf J A).obj a) ≅ (constantSheaf K A).obj a :=
  ((G.sheafPushforwardContinuous A J K).inv.mapIso (pushConst J K G A a)).symm ≪≫
    ((G.sheafPushforwardContinuous A J K).asEquivalence.unitIso.app _).symm

end General

section Lift

variable (Y₀ : Scheme.{v})

/-- Reader B's constant sheaf `ℤ` (`ReaderTateB.ZZ`), on `SheafHTransport.JU`. -/
abbrev ZZ (X : Scheme.{u}) : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1} :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, u + 1} (SheafHTransport.JU X)
  (constantSheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The constant sheaf on `JU Y₀` with values in the larger universe. -/
abbrev ZZw : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} :=
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  (constantSheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}).obj (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))

/-- Step 0: the change of value universe. -/
def ulZZ : (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj (ZZ Y₀) ≅ ZZw.{w, v} Y₀ :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Y₀)
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  let e : ULift.{w + 1} (ULift.{v + 1} ℤ) ≃+ ULift.{max v w + 1} ℤ :=
    AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)
  (constantCommuteCompose (SheafHTransport.JU Y₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}).app
      (AddCommGrpCat.of (ULift.{v + 1} ℤ)) ≪≫
    (constantSheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}).mapIso
      (e.toAddCommGrpIso : AddCommGrpCat.of (ULift.{w + 1} (ULift.{v + 1} ℤ)) ≅ AddCommGrpCat.of (ULift.{max v w + 1} ℤ)) ≪≫
    Iso.refl _

end Lift

section Chain

variable (Y₀ : Scheme.{v})


theorem hasSheafifySmall (Y : Scheme.{u}) (A : Type t) [Category.{s} A] [HasSheafify (SheafHTransport.JU Y) A] :
    HasSheafify Y.smallEtaleTopology A :=
  (ULiftHom.equiv : Y.Etale ≌ SheafHTransport.EtU Y).hasSheafify Y.smallEtaleTopology (SheafHTransport.JU Y) A

/-- **The chain sends the constant sheaf `ℤ` to the constant sheaf `ℤ`.** -/
def chainZZ : (UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj (ZZw.{w, v} Y₀) ≅ ZZ (schemeLift.{w, v}.obj Y₀) :=
  haveI := UnivEtaleSheaf.hasLimits0.{w, v}
  haveI := UnivEtaleSheaf.hasLimits1.{w, v}
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  haveI := hasSheafifySmall Y₀ AddCommGrpCat.{max v w + 1}
  haveI := hasSheafifySmall (schemeLift.{w, v}.obj Y₀) AddCommGrpCat.{max v w + 1}
  haveI : HasSheafify (Scheme.AffineEtale.topology Y₀) AddCommGrpCat.{max v w + 1} :=
    haveI := UnivSheafUlift.hasSheafifyBig.{max v w + 1, v}
      ((equivSmallModel.{v} Y₀.AffineEtale).inverse.inducedTopology (Scheme.AffineEtale.topology Y₀))
    hasSheafifyEssentiallySmallSite.{v} (Scheme.AffineEtale.topology Y₀) AddCommGrpCat.{max v w + 1}
  haveI : HasSheafify (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} :=
    haveI := UnivSheafUlift.hasSheafifyBig.{max v w + 1, max v w}
      ((equivSmallModel.{max v w} (schemeLift.{w, v}.obj Y₀).AffineEtale).inverse.inducedTopology
        (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)))
    hasSheafifyEssentiallySmallSite.{max v w} (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}
  let G1 := (ULiftHom.equiv.symm : SheafHTransport.EtU Y₀ ≌ Y₀.Etale).inverse
  haveI : (G1.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} Y₀.smallEtaleTopology (SheafHTransport.JU Y₀)).IsEquivalence :=
    (UnivEtaleSheaf.congrJU Y₀ AddCommGrpCat.{max v w + 1}).isEquivalence_functor
  let L := schemeLift.{w, v}.obj Y₀
  let G3 := (UnivAffineEtale.equivAE.{w, v} Y₀).inverse
  haveI : (G3.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} (Scheme.AffineEtale.topology L)
      (Scheme.AffineEtale.topology Y₀)).IsEquivalence :=
    (UnivAffineEtale.sheafEquivAE.{w, v} Y₀ AddCommGrpCat.{max v w + 1}).isEquivalence_functor
  let G5 := (ULiftHom.equiv.symm : SheafHTransport.EtU L ≌ L.Etale).functor
  haveI : G5.IsDenseSubsite (SheafHTransport.JU L) L.smallEtaleTopology :=
    inferInstanceAs ((ULiftHom.equiv.inverse : SheafHTransport.EtU L ⥤ L.Etale).IsDenseSubsite
      ((ULiftHom.equiv.inverse : SheafHTransport.EtU L ⥤ L.Etale).inducedTopology L.smallEtaleTopology)
      L.smallEtaleTopology)
  haveI : (G5.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} (SheafHTransport.JU L) L.smallEtaleTopology).IsEquivalence :=
    (UnivEtaleSheaf.congrJU L AddCommGrpCat.{max v w + 1}).isEquivalence_inverse
  let t1 := pushConst Y₀.smallEtaleTopology (SheafHTransport.JU Y₀) G1 AddCommGrpCat.{max v w + 1} (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))
  let t2 := (UnivEtaleSheaf.affineEquiv Y₀ AddCommGrpCat.{max v w + 1}).symm.functor.mapIso t1 ≪≫
    pushConst (Scheme.AffineEtale.topology Y₀) Y₀.smallEtaleTopology (Scheme.AffineEtale.Spec Y₀) AddCommGrpCat.{max v w + 1} (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))
  let t3 := (UnivAffineEtale.sheafEquivAE.{w, v} Y₀ AddCommGrpCat.{max v w + 1}).functor.mapIso t2 ≪≫
    pushConst (Scheme.AffineEtale.topology L) (Scheme.AffineEtale.topology Y₀) G3 AddCommGrpCat.{max v w + 1} (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))
  let t4 := (UnivEtaleSheaf.affineEquiv L AddCommGrpCat.{max v w + 1}).functor.mapIso t3 ≪≫
    invConst (Scheme.AffineEtale.topology L) L.smallEtaleTopology (Scheme.AffineEtale.Spec L) AddCommGrpCat.{max v w + 1} (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))
  (UnivEtaleSheaf.congrJU L AddCommGrpCat.{max v w + 1}).symm.functor.mapIso t4 ≪≫
    pushConst (SheafHTransport.JU L) L.smallEtaleTopology G5 AddCommGrpCat.{max v w + 1} (AddCommGrpCat.of (ULift.{max v w + 1} ℤ))

/-- **`liftSh` sends the constant sheaf `ℤ` of `Y₀` to the constant sheaf `ℤ` of its universe lift.** -/
def liftZZ : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (ZZ Y₀) ≅ ZZ (schemeLift.{w, v}.obj Y₀) :=
  (UnivEtaleSheaf.chain.{w, v} Y₀).functor.mapIso (ulZZ.{w, v} Y₀) ≪≫ chainZZ.{w, v} Y₀

end Chain

end

end UnivConstLift
