import Lean
open Lean
/-! Run 2026-12-17T0827Z (annex LIV), from runs/2026-12-17T0627Z/kernel/ListConsts.lean.
`lake env lean --run scripts/external/module_consts.lean <Module>...` prints every constant declared in each module
(internal names such as `_proof_i` and `match_i` excepted: they are exported with the declarations that use them).
replay.sh exports these with their dependencies for nanoda when the module was compiled with the Lean kernel
skipped (KERNEL_SKIP=1), so that nanoda checks every declaration of it, not only the targets' dependencies.
Fails (exit 1) on a module that is not found or declares nothing. -/
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.map fun m => ({module := m} : Import)).toArray {} (loadExts := false)
  for mod in mods do
    let some idx := env.getModuleIdx? mod | do IO.eprintln s!"module_consts: no module {mod}"; return 1
    let mut k := 0
    for (n, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx && !n.isInternal then
        IO.println n; k := k + 1
    if k == 0 then IO.eprintln s!"module_consts: {mod} declares no constant"; return 1
    IO.eprintln s!"module_consts: {mod}: {k} constants"
  return 0
