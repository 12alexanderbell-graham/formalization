import Closure.UnivBaseLift

/-!
# Restriction along base change and the universe lift: the push and pull squares of the chain (general tool)

Run 2026-12-25T1627Z, piece (u4), pullback part. Mathlib only. For `Y₀ Z₀ : Scheme.{v}`, values
`B := AddCommGrpCat.{max v w + 1}` (`UnivEtaleSheaf.chain`):

* `liftEtU` is continuous for reader B's topologies (`SheafHTransport.JU`); `resU`: restriction along it;
* **`chainInvU`**: `(chain Y₀).inverse ≅ resU Y₀` (from `UnivEtLift.midInv`): the inverse of the chain computes
  sections, `(chain.inverse F)(U) = F(liftEtU U)`;
* for continuous `Φ : EtU Z₀ ⥤ EtU Y₀`, `Ψ : EtU (L Z₀) ⥤ EtU (L Y₀)` and `e : liftEtU Z₀ ⋙ Ψ ≅ Φ ⋙ liftEtU Y₀`
  (for reader B's `siteMap g` and `siteMap (L.map g)`: `UnivBaseLift.siteLift g`):
  **`invSquare`**: `chain_Y.inverse ⋙ Φ_* ≅ Ψ_* ⋙ chain_Z.inverse` (restriction along `Φ`, `Ψ`, values `B`);
  **`pushSq`**: its mate along the two equivalences, `Φ_* ⋙ chain_Z.functor ⟶ chain_Y.functor ⋙ Ψ_*`;
  **`pullSq adj₁ adj₂`**: for any left adjoints `L₁ ⊣ Φ_*`, `L₂ ⊣ Ψ_*` (reader B's `pull`), the mate
  `chain_Z.functor ⋙ L₂ ⟶ L₁ ⋙ chain_Y.functor`, and **`isIso_pullSq`**: it is an isomorphism (the iterated mate of
  an isomorphism is a conjugate, Mathlib's `iterated_mateEquiv_conjugateEquiv_symm`);
* `pushSqUl`: the value lift `UnivSheafUlift.ul` commutes with `Φ_*` (`Iso.refl` on underlying presheaves).
-/

universe w v u t s

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivPushLift

noncomputable section

open UnivBaseLift

/-- `liftEtU` is continuous for reader B's étale topologies. -/
instance cont_liftEtU (Y₀ : Scheme.{v}) : (liftEtU.{w, v} Y₀).IsContinuous (SheafHTransport.JU Y₀)
    (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) := by
  let L := schemeLift.{w, v}.obj Y₀
  have : (ULiftHom.equiv.inverse : SheafHTransport.EtU Y₀ ⥤ Y₀.Etale).IsContinuous (SheafHTransport.JU Y₀)
      Y₀.smallEtaleTopology := inferInstance
  have : (ULiftHom.equiv.functor : L.Etale ⥤ SheafHTransport.EtU L).IsContinuous L.smallEtaleTopology
      (SheafHTransport.JU L) :=
    inferInstanceAs ((ULiftHom.equiv.symm : SheafHTransport.EtU L ≌ L.Etale).inverse.IsContinuous
      L.smallEtaleTopology (SheafHTransport.JU L))
  have := Functor.isContinuous_comp (UnivEtLift.liftEt.{w, v} Y₀) (ULiftHom.equiv.functor : L.Etale ⥤ _)
    Y₀.smallEtaleTopology L.smallEtaleTopology (SheafHTransport.JU L)
  exact Functor.isContinuous_comp (ULiftHom.equiv.inverse : SheafHTransport.EtU Y₀ ⥤ Y₀.Etale)
    (UnivEtLift.liftEt.{w, v} Y₀ ⋙ ULiftHom.equiv.functor) (SheafHTransport.JU Y₀) Y₀.smallEtaleTopology
    (SheafHTransport.JU L)

/-- Restriction along `liftEtU`. -/
abbrev resU (Y₀ : Scheme.{v}) (A : Type t) [Category.{s} A] :
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) A ⥤ Sheaf (SheafHTransport.JU Y₀) A :=
  (liftEtU.{w, v} Y₀).sheafPushforwardContinuous A (SheafHTransport.JU Y₀)
    (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))

/-- **The inverse of the chain is the restriction along `liftEtU`.** -/
def chainInvU (Y₀ : Scheme.{v}) :
    (UnivEtaleSheaf.chain.{w, v} Y₀).inverse ≅ resU.{w, v} Y₀ AddCommGrpCat.{max v w + 1} :=
  haveI := UnivEtaleSheaf.hasLimits0.{w, v}
  haveI := UnivEtaleSheaf.hasLimits1.{w, v}
  (Functor.isoWhiskerLeft (UnivEtaleSheaf.congrJU (schemeLift.{w, v}.obj Y₀) AddCommGrpCat.{max v w + 1}).functor
      (Functor.isoWhiskerRight (UnivEtLift.midInv.{w, v} Y₀ AddCommGrpCat.{max v w + 1})
        (UnivEtaleSheaf.congrJU Y₀ AddCommGrpCat.{max v w + 1}).inverse) :
    (UnivEtaleSheaf.chain.{w, v} Y₀).inverse ≅ _) ≪≫
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

section Iterated

variable {A : Type*} {B : Type*} {C : Type*} {D : Type*} [Category A] [Category B] [Category C] [Category D]
  {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}

/-- The iterated mate of an isomorphism is an isomorphism (stated over variables: on the concrete sheaf categories
`unfold` + `rw` timed out). -/
theorem isIso_iterated (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)
    (α : TwoSquare U₂ R₂ R₁ U₁) [IsIso α.natTrans] :
    IsIso ((mateEquiv adj₁ adj₂).symm ((mateEquiv adj₄ adj₃).symm α)).natTrans := by
  rw [iterated_mateEquiv_conjugateEquiv_symm]
  have : IsIso (α.natTrans) := ‹_›
  change IsIso ((conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂)).symm α.natTrans)
  infer_instance

end Iterated

section Square

variable {Y₀ Z₀ : Scheme.{v}} (Φ : SheafHTransport.EtU Z₀ ⥤ SheafHTransport.EtU Y₀)
  (Ψ : SheafHTransport.EtU (schemeLift.{w, v}.obj Z₀) ⥤ SheafHTransport.EtU (schemeLift.{w, v}.obj Y₀))
  [Φ.IsContinuous (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)]
  [Ψ.IsContinuous (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))]
  (e : liftEtU.{w, v} Z₀ ⋙ Ψ ≅ Φ ⋙ liftEtU.{w, v} Y₀)

/-- Restriction along `Φ`, values `AddCommGrpCat.{max v w + 1}`. -/
abbrev pushB : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU Z₀) AddCommGrpCat.{max v w + 1} :=
  Φ.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)

/-- Restriction along `Ψ`. -/
abbrev pushL : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) AddCommGrpCat.{max v w + 1} :=
  Ψ.sheafPushforwardContinuous AddCommGrpCat.{max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀))
    (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))

/-- Restrictions along `liftEtU` and along `Φ`, `Ψ` commute. -/
def resSquare : resU.{w, v} Y₀ AddCommGrpCat.{max v w + 1} ⋙ pushB Φ ≅ pushL.{w, v} Ψ ⋙
    resU.{w, v} Z₀ AddCommGrpCat.{max v w + 1} :=
  haveI := Functor.isContinuous_comp Φ (liftEtU.{w, v} Y₀) (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)
    (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  haveI := Functor.isContinuous_comp (liftEtU.{w, v} Z₀) Ψ (SheafHTransport.JU Z₀)
    (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  Functor.sheafPushforwardContinuousComp Φ (liftEtU.{w, v} Y₀) AddCommGrpCat.{max v w + 1} (SheafHTransport.JU Z₀)
      (SheafHTransport.JU Y₀) (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) ≪≫
    Functor.sheafPushforwardContinuousIso e.symm AddCommGrpCat.{max v w + 1} (SheafHTransport.JU Z₀)
      (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) ≪≫
    (Functor.sheafPushforwardContinuousComp (liftEtU.{w, v} Z₀) Ψ AddCommGrpCat.{max v w + 1}
      (SheafHTransport.JU Z₀) (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀))
      (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))).symm

/-- **The chain and restriction along base change, inverse form.** -/
def invSquare : (UnivEtaleSheaf.chain.{w, v} Y₀).inverse ⋙ pushB Φ ≅
    pushL.{w, v} Ψ ⋙ (UnivEtaleSheaf.chain.{w, v} Z₀).inverse :=
  Functor.isoWhiskerRight (chainInvU.{w, v} Y₀) (pushB Φ) ≪≫ resSquare.{w, v} Φ Ψ e ≪≫
    Functor.isoWhiskerLeft (pushL.{w, v} Ψ) (chainInvU.{w, v} Z₀).symm

/-- **The push square of the chain**: the mate of `invSquare` along the two equivalences. -/
def pushSq : TwoSquare (pushB Φ) (UnivEtaleSheaf.chain.{w, v} Y₀).functor
    (UnivEtaleSheaf.chain.{w, v} Z₀).functor (pushL.{w, v} Ψ) :=
  (mateEquiv (UnivEtaleSheaf.chain.{w, v} Y₀).toAdjunction (UnivEtaleSheaf.chain.{w, v} Z₀).toAdjunction).symm
    (TwoSquare.mk _ _ _ _ (invSquare.{w, v} Φ Ψ e).hom)

variable {L₁ : Sheaf (SheafHTransport.JU Z₀) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1}}
  {L₂ : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Z₀)) AddCommGrpCat.{max v w + 1} ⥤
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}}
  (adj₁ : L₁ ⊣ pushB Φ) (adj₂ : L₂ ⊣ pushL.{w, v} Ψ)

/-- **The pull square of the chain**: `chain_Z ⋙ L₂ ⟶ L₁ ⋙ chain_Y`, the mate of `pushSq`. -/
def pullSq : TwoSquare (UnivEtaleSheaf.chain.{w, v} Z₀).functor L₁ L₂ (UnivEtaleSheaf.chain.{w, v} Y₀).functor :=
  (mateEquiv adj₁ adj₂).symm (pushSq.{w, v} Φ Ψ e)

/-- **The pull square of the chain is an isomorphism.** -/
instance isIso_pullSq : IsIso (pullSq.{w, v} Φ Ψ e adj₁ adj₂).natTrans := by
  have : IsIso (TwoSquare.mk _ _ _ _ (invSquare.{w, v} Φ Ψ e).hom).natTrans :=
    (inferInstance : IsIso (invSquare.{w, v} Φ Ψ e).hom)
  exact isIso_iterated adj₁ adj₂ (UnivEtaleSheaf.chain.{w, v} Z₀).toAdjunction
    (UnivEtaleSheaf.chain.{w, v} Y₀).toAdjunction _

end Square

/-! ## The value lift and restriction -/

section Ul

variable {Y₀ Z₀ : Scheme.{v}} (Φ : SheafHTransport.EtU Z₀ ⥤ SheafHTransport.EtU Y₀)
  [Φ.IsContinuous (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀)]

/-- **The value lift commutes with restriction.** -/
def pushSqUl : Φ.sheafPushforwardContinuous AddCommGrpCat.{v + 1} (SheafHTransport.JU Z₀) (SheafHTransport.JU Y₀) ⋙
      UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Z₀) ≅
    UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀) ⋙ pushB.{w, v} Φ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Ul

end

end UnivPushLift
