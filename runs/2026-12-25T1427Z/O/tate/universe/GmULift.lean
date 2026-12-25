import Closure.UnivConstLift

/-!
# Reader B's `𝔾_m` along `UnivEtaleSheaf.liftSh` (general tool)

Run 2026-12-25T1427Z, piece (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

* `pushSh`, `invSh`: restriction along a dense subsite whose pushforward is an equivalence, and its inverse, commute
  with sheafification of any presheaf (Mathlib's `sheafEquivSheafificationCompatibility`; `UnivConstLift.pushConst`
  is the constant case);
* **`chainSh`**: `UnivEtaleSheaf.chain` sends the sheafification of a presheaf `P` on reader B's site of `Y₀` to the
  sheafification of a presheaf `Q` on the lift's étale site, given an isomorphism of the two on the lift's affine
  étale site (`h`);
* `unitsUlift`: units of a commutative ring commute with the universe lift; `gammaAE`: on the affine étale site,
  global sections of `Spec R` are `R` (Mathlib's `ΓSpecIso`, natural);
* **`liftGm`**: `liftSh` sends reader B's `𝔾_m` of `Y₀` (`Gm`, as in reader B's file) to reader B's `𝔾_m` of the lift.
-/

universe w v u t s u₁ v₁ u₂ v₂

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivGmLift

noncomputable section

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsDenseSubsite J K] (A : Type t) [Category.{s} A]
  [(G.sheafPushforwardContinuous A J K).IsEquivalence] [HasWeakSheafify J A] [HasWeakSheafify K A]

/-- **Restriction along a dense subsite commutes with sheafification.** -/
def pushSh (P : Dᵒᵖ ⥤ A) :
    (G.sheafPushforwardContinuous A J K).obj ((presheafToSheaf K A).obj P) ≅
      (presheafToSheaf J A).obj (G.op ⋙ P) :=
  ((Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).app P).symm

/-- And so does its inverse. -/
def invSh (P : Dᵒᵖ ⥤ A) :
    (G.sheafPushforwardContinuous A J K).inv.obj ((presheafToSheaf J A).obj (G.op ⋙ P)) ≅
      (presheafToSheaf K A).obj P :=
  ((G.sheafPushforwardContinuous A J K).inv.mapIso (pushSh J K G A P)).symm ≪≫
    ((G.sheafPushforwardContinuous A J K).asEquivalence.unitIso.app _).symm

end General

section Chain

variable (Y₀ : Scheme.{v})

/-- Sheafification on reader B's site of `Y₀`, values `AddCommGrpCat.{max v w + 1}`. -/
abbrev shY (P : (SheafHTransport.EtU Y₀)ᵒᵖ ⥤ AddCommGrpCat.{max v w + 1}) :
    Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} :=
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  (presheafToSheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}).obj P

/-- Sheafification on reader B's site of the lift. -/
abbrev shL (P : (SheafHTransport.EtU (schemeLift.{w, v}.obj Y₀))ᵒᵖ ⥤ AddCommGrpCat.{max v w + 1}) :
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  (presheafToSheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}).obj P

/-- **The chain sends a sheafified presheaf to a sheafified presheaf**, given the comparison of the two presheaves on
the lift's small affine étale site. -/
def chainSh (P : (SheafHTransport.EtU Y₀)ᵒᵖ ⥤ AddCommGrpCat.{max v w + 1})
    (Q : (schemeLift.{w, v}.obj Y₀).Etaleᵒᵖ ⥤ AddCommGrpCat.{max v w + 1})
    (h : (UnivAffineEtale.equivAE.{w, v} Y₀).inverse.op ⋙ (Scheme.AffineEtale.Spec Y₀).op ⋙
        (ULiftHom.equiv.symm : SheafHTransport.EtU Y₀ ≌ Y₀.Etale).inverse.op ⋙ P ≅
      (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).op ⋙ Q) :
    (UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj (shY.{w, v} Y₀ P) ≅
      shL.{w, v} Y₀ ((ULiftHom.equiv.symm : SheafHTransport.EtU (schemeLift.{w, v}.obj Y₀) ≌
        (schemeLift.{w, v}.obj Y₀).Etale).functor.op ⋙ Q) :=
  haveI := UnivEtaleSheaf.hasLimits0.{w, v}
  haveI := UnivEtaleSheaf.hasLimits1.{w, v}
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  haveI := UnivConstLift.hasSheafifySmall Y₀ AddCommGrpCat.{max v w + 1}
  haveI := UnivConstLift.hasSheafifySmall (schemeLift.{w, v}.obj Y₀) AddCommGrpCat.{max v w + 1}
  haveI : HasSheafify (Scheme.AffineEtale.topology Y₀) AddCommGrpCat.{max v w + 1} :=
    haveI := UnivSheafUlift.hasSheafifyBig.{max v w + 1, v}
      ((equivSmallModel.{v} Y₀.AffineEtale).inverse.inducedTopology (Scheme.AffineEtale.topology Y₀))
    hasSheafifyEssentiallySmallSite.{v} (Scheme.AffineEtale.topology Y₀) AddCommGrpCat.{max v w + 1}
  haveI : HasSheafify (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} :=
    haveI := UnivSheafUlift.hasSheafifyBig.{max v w + 1, max v w}
      ((equivSmallModel.{max v w} (schemeLift.{w, v}.obj Y₀).AffineEtale).inverse.inducedTopology
        (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)))
    hasSheafifyEssentiallySmallSite.{max v w} (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀))
      AddCommGrpCat.{max v w + 1}
  let G1 := (ULiftHom.equiv.symm : SheafHTransport.EtU Y₀ ≌ Y₀.Etale).inverse
  haveI : (G1.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} Y₀.smallEtaleTopology
      (SheafHTransport.JU Y₀)).IsEquivalence :=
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
  haveI : (G5.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} (SheafHTransport.JU L)
      L.smallEtaleTopology).IsEquivalence :=
    (UnivEtaleSheaf.congrJU L AddCommGrpCat.{max v w + 1}).isEquivalence_inverse
  let t1 := pushSh Y₀.smallEtaleTopology (SheafHTransport.JU Y₀) G1 AddCommGrpCat.{max v w + 1} P
  let t2 := (UnivEtaleSheaf.affineEquiv Y₀ AddCommGrpCat.{max v w + 1}).symm.functor.mapIso t1 ≪≫
    pushSh (Scheme.AffineEtale.topology Y₀) Y₀.smallEtaleTopology (Scheme.AffineEtale.Spec Y₀)
      AddCommGrpCat.{max v w + 1} (G1.op ⋙ P)
  let t3 := (UnivAffineEtale.sheafEquivAE.{w, v} Y₀ AddCommGrpCat.{max v w + 1}).functor.mapIso t2 ≪≫
    pushSh (Scheme.AffineEtale.topology L) (Scheme.AffineEtale.topology Y₀) G3 AddCommGrpCat.{max v w + 1}
      ((Scheme.AffineEtale.Spec Y₀).op ⋙ G1.op ⋙ P) ≪≫
    (presheafToSheaf (Scheme.AffineEtale.topology L) AddCommGrpCat.{max v w + 1}).mapIso h
  let t4 := (UnivEtaleSheaf.affineEquiv L AddCommGrpCat.{max v w + 1}).functor.mapIso t3 ≪≫
    invSh (Scheme.AffineEtale.topology L) L.smallEtaleTopology (Scheme.AffineEtale.Spec L)
      AddCommGrpCat.{max v w + 1} Q
  (UnivEtaleSheaf.congrJU L AddCommGrpCat.{max v w + 1}).symm.functor.mapIso t4 ≪≫
    pushSh (SheafHTransport.JU L) L.smallEtaleTopology G5 AddCommGrpCat.{max v w + 1} Q

end Chain

section Units

/-- Units of a commutative ring, written additively. -/
abbrev unitsF : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

/-- The units of `ULift R` are `ULift` of the units of `R`. -/
def unitsUliftEquiv (R : CommRingCat.{v}) :
    Additive (CommRingCat.uliftFunctor.{w, v}.obj R)ˣ ≃+ ULift.{w} (Additive Rˣ) :=
  (MulEquiv.toAdditive (Units.mapEquiv (MulEquiv.ulift : ULift.{w} R ≃* R))).trans AddEquiv.ulift.symm

/-- **Units commute with the universe lift.** -/
def unitsUlift : CommRingCat.uliftFunctor.{w, v} ⋙ unitsF.{max v w} ≅
    unitsF.{v} ⋙ AddCommGrpCat.uliftFunctor.{w, v} :=
  NatIso.ofComponents (fun R => (unitsUliftEquiv.{w, v} R).toAddCommGrpIso) (fun {R S} f => by
    ext x
    rfl)

/-- `ULift ∘ ULift` at two pairs of universes with the same top. -/
def uliftUlift : AddCommGrpCat.uliftFunctor.{v + 1, v} ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≅
    AddCommGrpCat.uliftFunctor.{w, v} ⋙ AddCommGrpCat.uliftFunctor.{max v w + 1, max v w} :=
  NatIso.ofComponents (fun M => (AddEquiv.ulift.trans (AddEquiv.ulift.trans
      (AddEquiv.ulift.symm.trans AddEquiv.ulift.symm)) :
      ULift.{w + 1} (ULift.{v + 1} M) ≃+ ULift.{max v w + 1} (ULift.{w} M)).toAddCommGrpIso) (fun {M N} f => by
    ext x
    rfl)

/-- The rings of the small affine étale site. -/
def ringsAE (S : Scheme.{u}) : S.AffineEtaleᵒᵖ ⥤ CommRingCat.{u} where
  obj X := X.unop.left.unop
  map f := f.unop.left.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **On the small affine étale site, `Γ(Spec R)` is `R`**, naturally. -/
def gammaAE (S : Scheme.{u}) :
    (Scheme.AffineEtale.Spec S).op ⋙ (Scheme.Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ ≅ ringsAE S :=
  NatIso.ofComponents (fun X => Scheme.ΓSpecIso X.unop.left.unop) (fun {X Y} f =>
    Scheme.ΓSpecIso_naturality f.unop.left.unop)

/-- `liftAE` is `R ↦ ULift R` on rings. -/
def ringsLift (Y₀ : Scheme.{v}) :
    (UnivAffineEtale.liftAE.{w, v} Y₀).op ⋙ ringsAE (schemeLift.{w, v}.obj Y₀) ≅
      ringsAE Y₀ ⋙ CommRingCat.uliftFunctor.{w, v} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Units

section Gm

/-- Reader B's units presheaf (`ReaderTateB.unitsPresheaf`), on `SheafHTransport.EtU`. -/
abbrev unitsPresheaf (X : Scheme.{u}) : (SheafHTransport.EtU X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (ULiftHom.equiv.inverse : SheafHTransport.EtU X ⥤ X.Etale).op ⋙
    (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Reader B's `𝔾_m` (`ReaderTateB.Gm`), on `SheafHTransport.JU`. -/
abbrev Gm (X : Scheme.{u}) : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1} :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, u + 1} (SheafHTransport.JU X)
  (presheafToSheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1}).obj (unitsPresheaf X)

variable (Y₀ : Scheme.{v})

/-- Step 0: the change of value universe. -/
def ulGm : (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj (Gm Y₀) ≅
    shY.{w, v} Y₀ (unitsPresheaf Y₀ ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1}) :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Y₀)
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  ((sheafComposeNatIso (SheafHTransport.JU Y₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
    (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app (unitsPresheaf Y₀)).symm

/-- The comparison of the two units presheaves on the lift's affine étale site. -/
def unitsAE : (UnivAffineEtale.equivAE.{w, v} Y₀).inverse.op ⋙ (Scheme.AffineEtale.Spec Y₀).op ⋙
      (ULiftHom.equiv.symm : SheafHTransport.EtU Y₀ ≌ Y₀.Etale).inverse.op ⋙
        (unitsPresheaf Y₀ ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1}) ≅
    (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).op ⋙
      ((Scheme.Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ ⋙ unitsF ⋙
        AddCommGrpCat.uliftFunctor.{max v w + 1, max v w}) :=
  let G3 := (UnivAffineEtale.equivAE.{w, v} Y₀).inverse
  let R := ringsAE (schemeLift.{w, v}.obj Y₀) ⋙ unitsF ⋙ AddCommGrpCat.uliftFunctor.{max v w + 1, max v w}
  let a : (Scheme.AffineEtale.Spec Y₀).op ⋙
      (ULiftHom.equiv.symm : SheafHTransport.EtU Y₀ ≌ Y₀.Etale).inverse.op ⋙
        (unitsPresheaf Y₀ ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1}) ≅
      ringsAE Y₀ ⋙ unitsF ⋙ AddCommGrpCat.uliftFunctor.{v + 1, v} ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1} :=
    Functor.isoWhiskerRight (gammaAE Y₀)
      (unitsF ⋙ AddCommGrpCat.uliftFunctor.{v + 1, v} ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1})
  let b : ringsAE Y₀ ⋙ unitsF ⋙ AddCommGrpCat.uliftFunctor.{v + 1, v} ⋙
        AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≅
      ringsAE Y₀ ⋙ CommRingCat.uliftFunctor.{w, v} ⋙ unitsF ⋙
        AddCommGrpCat.uliftFunctor.{max v w + 1, max v w} :=
    Functor.isoWhiskerLeft (ringsAE Y₀ ⋙ unitsF) uliftUlift.{w, v} ≪≫
      Functor.isoWhiskerLeft (ringsAE Y₀) (Functor.isoWhiskerRight unitsUlift.{w, v}.symm
        AddCommGrpCat.uliftFunctor.{max v w + 1, max v w})
  let c : G3.op ⋙ ringsAE Y₀ ⋙ CommRingCat.uliftFunctor.{w, v} ⋙ unitsF ⋙
        AddCommGrpCat.uliftFunctor.{max v w + 1, max v w} ≅ R :=
    Functor.isoWhiskerLeft G3.op (Functor.isoWhiskerRight (ringsLift.{w, v} Y₀).symm
        (unitsF ⋙ AddCommGrpCat.uliftFunctor.{max v w + 1, max v w})) ≪≫
      Functor.isoWhiskerRight (NatIso.op (UnivAffineEtale.equivAE.{w, v} Y₀).counitIso).symm R
  let d : (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).op ⋙
      ((Scheme.Etale.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ ⋙ unitsF ⋙
        AddCommGrpCat.uliftFunctor.{max v w + 1, max v w}) ≅ R :=
    Functor.isoWhiskerRight (gammaAE (schemeLift.{w, v}.obj Y₀)) (unitsF ⋙ AddCommGrpCat.uliftFunctor.{max v w + 1, max v w})
  Functor.isoWhiskerLeft G3.op (a ≪≫ b) ≪≫ c ≪≫ d.symm

/-- The chain applied to the lifted `𝔾_m`. -/
def chainGm : (UnivEtaleSheaf.chain.{w, v} Y₀).functor.obj
      (shY.{w, v} Y₀ (unitsPresheaf Y₀ ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1})) ≅
    Gm (schemeLift.{w, v}.obj Y₀) :=
  chainSh.{w, v} Y₀ _ _ (unitsAE.{w, v} Y₀)

/-- **`liftSh` sends reader B's `𝔾_m` of `Y₀` to reader B's `𝔾_m` of its universe lift.** -/
def liftGm : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀) :=
  (UnivEtaleSheaf.chain.{w, v} Y₀).functor.mapIso (ulGm.{w, v} Y₀) ≪≫ chainGm.{w, v} Y₀

end Gm

section Mu

/-- Reader B's `μ_N` (`ReaderTateB.mu`), on `SheafHTransport.JU`. -/
abbrev mu (X : Scheme.{u}) (N : ℕ) : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1} :=
  kernel (N • 𝟙 (Gm X))

variable (Y₀ : Scheme.{v})

/-- `liftSh` is additive. -/
theorem additive_liftSh : (UnivEtaleSheaf.liftSh.{w, v} Y₀).Additive := by
  haveI : (UnivEtaleSheaf.chain.{w, v} Y₀).functor.Additive := Functor.additive_of_preserves_binary_products _
  change (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀) ⋙ (UnivEtaleSheaf.chain.{w, v} Y₀).functor).Additive
  infer_instance

/-- `liftSh` preserves finite limits. -/
theorem preservesFiniteLimits_liftSh : PreservesFiniteLimits (UnivEtaleSheaf.liftSh.{w, v} Y₀) := by
  change PreservesFiniteLimits (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀) ⋙
    (UnivEtaleSheaf.chain.{w, v} Y₀).functor)
  exact comp_preservesFiniteLimits _ _

/-- `liftSh` preserves finite colimits. -/
theorem preservesFiniteColimits_liftSh : PreservesFiniteColimits (UnivEtaleSheaf.liftSh.{w, v} Y₀) := by
  change PreservesFiniteColimits (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀) ⋙
    (UnivEtaleSheaf.chain.{w, v} Y₀).functor)
  exact comp_preservesFiniteColimits _ _

/-- **`liftSh` sends reader B's `μ_N` of `Y₀` to reader B's `μ_N` of its universe lift.** -/
def liftMu (N : ℕ) : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (mu Y₀ N) ≅ mu (schemeLift.{w, v}.obj Y₀) N :=
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  PreservesKernel.iso (UnivEtaleSheaf.liftSh.{w, v} Y₀) (N • 𝟙 (Gm Y₀)) ≪≫
    kernel.mapIso _ _ (liftGm.{w, v} Y₀) (liftGm.{w, v} Y₀) (by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
        Category.comp_id])

end Mu

end

end UnivGmLift
