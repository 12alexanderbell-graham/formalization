import Lean
open Lean
def main (args : List String) : IO Unit := do
  let mod := args[0]!.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {} (loadExts := false)
  let some idx := env.getModuleIdx? mod | throw (IO.userError "no module")
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then IO.println n
