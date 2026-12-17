import Lean
open Lean Elab Command
/-! Planted control for a module built with the Lean kernel skipped: an ill-typed theorem added directly.
With `-Ddebug.skipKernelTC=true` the environment accepts it; an independent kernel must reject it. -/
elab "plant_bad" : command => liftCoreM do
  addDecl (.thmDecl { name := `Ctl.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
plant_bad
theorem Ctl.good : True := True.intro
