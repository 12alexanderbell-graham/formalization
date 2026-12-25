import Closure.UnivPushLift
import Closure.UnivUlPull

/-!
# Pullback of étale sheaves commutes with the universe lift (general tool)

Run 2026-12-25T1627Z, piece (u4), pullback part, assembled. Mathlib only. For `Y₀ Z₀ : Scheme.{v}`, continuous
`Φ : EtU Z₀ ⥤ EtU Y₀`, `Ψ : EtU (L Z₀) ⥤ EtU (L Y₀)` with `e : liftEtU Z₀ ⋙ Ψ ≅ Φ ⋙ liftEtU Y₀` (reader B's
`siteMap g`, `siteMap (L.map g)`, `UnivBaseLift.siteLift g`), and ANY left adjoints `L_S ⊣ Φ_*` (values
`AddCommGrpCat.{v + 1}`, reader B's `pull g`) and `L_L ⊣ Ψ_*` (values `AddCommGrpCat.{max v w + 1}`, reader B's
`pull (L.map g)`):

* `pushSqLift`: `Φ_* ⋙ liftSh Z₀ ⟶ liftSh Y₀ ⋙ Ψ_*` (the value-lift square, then the chain's `pushSq`);
* **`pullSqLift`**: its mate, `liftSh Z₀ ⋙ L_L ⟶ L_S ⋙ liftSh Y₀`;
* **`isIso_pullSqLift`**: it is an isomorphism. It is the horizontal composite of the value-lift mate
  (`UnivUlPull.isIso_mate_sqU`, through a left adjoint of the restriction with values `AddCommGrpCat.{max v w + 1}` on
  the small site, `adjBig`) and the chain's mate (`UnivPushLift.isIso_pullSq`), by Mathlib's `mateEquiv_vcomp`;
* **`pullLiftIso`**: `liftSh Z₀ ⋙ L_L ≅ L_S ⋙ liftSh Y₀`.
-/

universe w v u t s

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv TwoSquare

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivPullLift

noncomputable section

open UnivBaseLift UnivPushLift

section HComp

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄] [Category C₅]
  [Category C₆] {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} {T' : C₂ ⥤ C₅} {R' : C₅ ⥤ C₆}
  {B' : C₄ ⥤ C₆}

theorem isIso_hComp (w : TwoSquare T L R B) (w' : TwoSquare T' R R' B') [IsIso w.natTrans] [IsIso w'.natTrans] :
    IsIso (w ≫ₕ w').natTrans := by
  dsimp only [TwoSquare.hComp]
  infer_instance

end HComp

variable {Y₀ Z₀ : Scheme.{v}} (Φ : SheafHTransport.EtU Z₀ ⥤ SheafHTransport.EtU Y₀)
  (Ψ : SheafHTransport.EtU (schemeLift.{w, v}.obj Z₀) ⥤ SheafHTransport.EtU (schemeLift.{w, v}.obj Y₀))
  [Φ.IsContinuous (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)]
  [Ψ.IsContinuous (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))]
  (e : liftEtU.{w, v} Z₀ ⋙ Ψ ≅ Φ ⋙ liftEtU.{w, v} Y₀)

/-- Restriction along `Φ`, values `AddCommGrpCat.{v + 1}` (reader B's `push g`). -/
abbrev pushS : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1} ⥤ Sheaf (SheafHTransport.JU Z₀) AddCommGrpCat.{v + 1} :=
  Φ.sheafPushforwardContinuous AddCommGrpCat.{v + 1} (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)

/-- The value-lift square (identity on underlying presheaves), in the form of `UnivUlPull.sqU`. -/
abbrev sqUl : TwoSquare (pushS Φ) (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀))
    (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Z₀)) (pushB.{w, v} Φ) :=
  UnivUlPull.sqU Φ (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}

/-- **The push square of `liftSh`.** -/
def pushSqLift : TwoSquare (pushS Φ) (UnivEtaleSheaf.liftSh.{w, v} Y₀) (UnivEtaleSheaf.liftSh.{w, v} Z₀)
    (pushL.{w, v} Ψ) :=
  sqUl.{w, v} Φ ≫ᵥ pushSq.{w, v} Φ Ψ e

/-- Pullback along `Φ` with values `AddCommGrpCat.{max v w + 1}` (Mathlib's construction). -/
def pullBig : Sheaf (SheafHTransport.JU Z₀) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} :=
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasColimitsBig.{max v w + 1, v + 1}
  Functor.sheafPullbackConstruction.sheafPullback Φ AddCommGrpCat.{max v w + 1} (SheafHTransport.JU Z₀)
    (SheafHTransport.JU Y₀)

/-- A left adjoint of the restriction along `Φ` with values `AddCommGrpCat.{max v w + 1}`. -/
def adjBig : pullBig.{w, v} Φ ⊣ pushB.{w, v} Φ :=
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasColimitsBig.{max v w + 1, v + 1}
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous Φ AddCommGrpCat.{max v w + 1}
    (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)

variable {LS : Sheaf (SheafHTransport.JU Z₀) AddCommGrpCat.{v + 1} ⥤ Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}}
  {LL : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}}
  (adjS : LS ⊣ pushS Φ) (adjL : LL ⊣ pushL.{w, v} Ψ)

/-- **The pull square of `liftSh`**: `liftSh Z₀ ⋙ L_L ⟶ L_S ⋙ liftSh Y₀`, the mate of `pushSqLift`. -/
def pullSqLift : TwoSquare (UnivEtaleSheaf.liftSh.{w, v} Z₀) LS LL (UnivEtaleSheaf.liftSh.{w, v} Y₀) :=
  (mateEquiv adjS adjL).symm (pushSqLift.{w, v} Φ Ψ e)

/-- `pullSqLift` is the composite of the value-lift mate and the chain's mate. -/
theorem pullSqLift_eq : pullSqLift.{w, v} Φ Ψ e adjS adjL =
    (mateEquiv adjS (adjBig.{w, v} Φ)).symm (sqUl.{w, v} Φ) ≫ₕ pullSq.{w, v} Φ Ψ e (adjBig.{w, v} Φ) adjL := by
  have h := mateEquiv_vcomp adjS (adjBig.{w, v} Φ) adjL ((mateEquiv adjS (adjBig.{w, v} Φ)).symm (sqUl.{w, v} Φ))
    (pullSq.{w, v} Φ Ψ e (adjBig.{w, v} Φ) adjL)
  simp only [pullSq, Equiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq _).mpr h.symm

/-- **Pullback of étale sheaves commutes with the universe lift.** -/
instance isIso_pullSqLift : IsIso (pullSqLift.{w, v} Φ Ψ e adjS adjL).natTrans := by
  rw [pullSqLift_eq]
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Z₀
  haveI := UnivSheafUlift.hasColimitsBig.{max v w + 1, v + 1}
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Z₀)
  have h1 := UnivUlPull.isIso_mate_sqU Φ (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)
    AddCommGrpCat.uliftFunctor.{w + 1, v + 1} adjS (adjBig.{w, v} Φ)
  exact isIso_hComp _ _

/-- **`liftSh Z₀ ⋙ L_L ≅ L_S ⋙ liftSh Y₀`.** -/
def pullLiftIso : UnivEtaleSheaf.liftSh.{w, v} Z₀ ⋙ LL ≅ LS ⋙ UnivEtaleSheaf.liftSh.{w, v} Y₀ :=
  asIso (pullSqLift.{w, v} Φ Ψ e adjS adjL).natTrans

end

end UnivPullLift
