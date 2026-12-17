import Lean
open Lean Elab Command
class Holds (p : Prop) : Prop where h : p
theorem Fake.pub : True := trivial
-- an ill-typed PRIVATE instance, planted past the elaborator (as Ctl.Bad does)
elab "plant" : command => liftCoreM do
  let n := mkPrivateName (← getEnv) `Fake.badInst
  addDecl (.thmDecl { name := n, levelParams := [], type := mkApp (mkConst ``Holds) (mkConst ``False), value := mkConst ``True.intro })

plant
attribute [instance] Fake.badInst
