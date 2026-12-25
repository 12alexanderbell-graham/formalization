import Closure.UnivAffineEtaleSite
import Closure.UnivSubUlift
import Closure.ExtTransport

/-!
# Étale `Ext` along the universe lift of the base scheme (general tool)

Run 2026-12-25T1227Z, piece (u3) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, complete. Mathlib only.
For `Y₀ : Scheme.{v}` and reader B's site `JU Y₀` (`Y₀.Etale` with hom-sets lifted, `SheafHTransport.JU`):

* `affineEquiv S A`: Mathlib's `Sheaf (AffineEtale.topology S) A ≌ Sheaf S.smallEtaleTopology A` for coefficients `A`
  with limits of size `u` only (Mathlib's `AffineEtale.sheafEquiv` asks `A`'s hom universe to be `u`);
* `chain Y₀ A : Sheaf (JU Y₀) A ≌ Sheaf (JU (schemeLift.obj Y₀)) A` (through the small étale sites, the affine étale
  sites and `UnivAffineEtale.sheafEquivAE`);
* **`extEquivLift`**: for abelian sheaves `F G` on reader B's site of `Y₀` and every `n`,
  `Ext F G n ≃+ Ext (liftSh F) (liftSh G) n`, where `liftSh = ul ⋙ chain` lands in sheaves on reader B's site of the
  lift, values in `AddCommGrpCat.{max v w + 1}`: the value universe and the scheme universe both lifted.
-/

universe w v u t s

open CategoryTheory Limits AlgebraicGeometry Abelian FFUniv

/- `UnivSheafUlift`'s instances are stated for values `AddCommGrpCat.{max v w}`; tried against a goal at one universe
(`AddCommGrpCat.{u + 1}`) they stop instance search at the constraint `max (u + 1) ?w =?= u + 1`. They are removed in
this file; where needed below they are given explicitly at their universes. -/
attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

namespace UnivEtaleSheaf

noncomputable section

section

variable (S : Scheme.{u}) (A : Type t) [Category.{s} A] [HasLimitsOfSize.{u, u} A]

instance isEquivalence_affine : ((Scheme.AffineEtale.Spec S).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology S) S.smallEtaleTopology).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _

/-- Sheaves on the small affine étale site and on the small étale site, any coefficients with limits of size `u`. -/
def affineEquiv : Sheaf (Scheme.AffineEtale.topology S) A ≌ Sheaf S.smallEtaleTopology A :=
  ((Scheme.AffineEtale.Spec S).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology S) S.smallEtaleTopology).asEquivalence.symm

end

section

variable (Y₀ : Scheme.{v})

/-! `UnivSheafUlift`'s instances at the universes used here, given explicitly (see the `attribute` line above). -/

theorem hasLimits0 : HasLimitsOfSize.{v, v} AddCommGrpCat.{max v w + 1} :=
  UnivSheafUlift.hasLimitsBig.{max v w + 1, v}

set_option linter.checkUnivs false in
theorem hasLimits1 : HasLimitsOfSize.{max v w, max v w} AddCommGrpCat.{max v w + 1} :=
  UnivSheafUlift.hasLimitsBig.{max v w + 1, max v w}

theorem hasSheafify0w : HasSheafify (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} :=
  UnivSheafUlift.hasSheafifyBig.{w + 1, v + 1} (SheafHTransport.JU Y₀)

/-- Reader B's site at universe `u`, Grothendieck abelian at `u + 1` (along `SheafHTransport.congrU`). -/
instance grothendieckJU (Y : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf (SheafHTransport.JU Y) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.of_equivalence (SheafHTransport.congrU Y).symm

/-- Reader B's site (`SheafHTransport.JU`) and the small étale site, any coefficients. -/
def congrJU (Y : Scheme.{u}) (A : Type t) [Category.{s} A] :
    Sheaf (SheafHTransport.JU Y) A ≌ Sheaf Y.smallEtaleTopology A :=
  (ULiftHom.equiv.symm : SheafHTransport.EtU Y ≌ Y.Etale).sheafCongr (SheafHTransport.JU Y) Y.smallEtaleTopology A

/-- **Sheaves on reader B's site of `Y₀` and of its universe lift**, coefficients `AddCommGrpCat.{max v w + 1}`. -/
def chain : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{max v w + 1} ≌
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} :=
  haveI := hasLimits0.{w, v}
  haveI := hasLimits1.{w, v}
  (congrJU Y₀ _).trans ((affineEquiv Y₀ _).symm.trans ((UnivAffineEtale.sheafEquivAE.{w, v} Y₀ _).trans
    ((affineEquiv (schemeLift.{w, v}.obj Y₀) _).trans (congrJU (schemeLift.{w, v}.obj Y₀) _).symm)))

/-- Abelian sheaves on reader B's site of `Y₀` to abelian sheaves on reader B's site of the lift. -/
def liftSh : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1} ⥤
    Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1} :=
  UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀) ⋙ (chain.{w, v} Y₀).functor

/-- **`Ext` of étale sheaves along the universe lift of the base and of the values.** -/
def extEquivLift (F G : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}) (n : ℕ) :
    Ext.{v + 1} F G n ≃+ Ext.{max v w + 1} ((liftSh.{w, v} Y₀).obj F) ((liftSh.{w, v} Y₀).obj G) n :=
  haveI := hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.isGrothendieckAbelianBig.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  (UnivSubUlift.extEquivUl.{w + 1} (SheafHTransport.JU Y₀) F G n).trans (ExtTransport.extEquiv (chain.{w, v} Y₀) n)

end

end

end UnivEtaleSheaf
