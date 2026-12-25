import Closure.UnivSubUlift
import Closure.ExtTransport

/-!
# Lifting the hom universe of the site, and `Ext` through both lifts (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u3a) of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md`. For a small site
`C : Type v` with topology `J`, and `bigTop J` the topology on `ULiftHom.{max v w} C` induced along
`ULiftHom.equiv` (`UnivSheafUlift.bigTop`):

* `sheafLiftEquiv J : Sheaf J AddCommGrpCat.{max v w} ≌ Sheaf (bigTop J) AddCommGrpCat.{max v w}` (`sheafCongr`);
* `liftAll J := ul J ⋙ (sheafLiftEquiv J).functor : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf (bigTop J) AddCommGrpCat.{max v w}`
  (value universe AND hom universe lifted: the shape of reader B's site at universe `u`);
* **`extEquivLiftAll`**: `Ext X Y n ≃+ Ext ((liftAll J).obj X) ((liftAll J).obj Y) n` for all abelian sheaves and every
  `n` (`UnivSubUlift.extEquivUl`, then `ExtTransport.extEquiv`).
-/

open CategoryTheory Limits GrothendieckTopology Abelian UnivSheafUlift

universe w v

namespace UnivSiteLift

noncomputable section

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-- Sheaves on `(C, J)` and on the hom-lifted site, values in `AddCommGrpCat.{max v w}`. -/
def sheafLiftEquiv : Sheaf J AddCommGrpCat.{max v w} ≌ Sheaf (bigTop.{w} J) AddCommGrpCat.{max v w} :=
  (ULiftHom.equiv : C ≌ ULiftHom.{max v w} C).sheafCongr J (bigTop.{w} J) AddCommGrpCat.{max v w}

instance isGrothendieckAbelianLift :
    IsGrothendieckAbelian.{max v w} (Sheaf (bigTop.{w} J) AddCommGrpCat.{max v w}) :=
  IsGrothendieckAbelian.of_equivalence (sheafLiftEquiv.{w} J)

instance : HasExt.{max v w} (Sheaf (bigTop.{w} J) AddCommGrpCat.{max v w}) := inferInstance

/-- Both lifts at once. -/
def liftAll : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf (bigTop.{w} J) AddCommGrpCat.{max v w} :=
  ul.{w} J ⋙ (sheafLiftEquiv.{w} J).functor

/-- **`Ext` through both lifts.** -/
def extEquivLiftAll (X Y : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    Ext.{v} X Y n ≃+ Ext.{max v w} ((liftAll.{w} J).obj X) ((liftAll.{w} J).obj Y) n :=
  (UnivSubUlift.extEquivUl.{w} J X Y n).trans (ExtTransport.extEquiv (sheafLiftEquiv.{w} J) n)

end

end UnivSiteLift
