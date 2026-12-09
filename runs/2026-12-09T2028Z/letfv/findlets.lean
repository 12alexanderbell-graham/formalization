import Lean.Elab.Command
import Std
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if out.size ≥ 300 then break
    if n.isInternal || (`Lean).isPrefixOf n then continue
    match ci with
    | .thmInfo t => if (t.value.find? (·.isLet)).isSome && t.value.approxDepth.toNat < 60 then out := out.push n
    | .defnInfo d => if (d.value.find? (·.isLet)).isSome && d.value.approxDepth.toNat < 60 then out := out.push n
    | _ => pure ()
  IO.println (" ".intercalate (out.toList.map toString))
