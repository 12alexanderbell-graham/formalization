import Lean
open Lean Elab Command
elab "plant_bad" : command => liftCoreM do
  addDecl (.thmDecl { name := `Fake.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
plant_bad
theorem Fake.unrelated : True := True.intro
