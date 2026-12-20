import Mathlib
/-! Print the types of selected constants of single outside .olean files without importing their dependencies
(run 2026-12-20T1227Z). `readModuleData` loads one module's own constants only; the types are printed with
`ppExpr` in an environment holding Mathlib, so OpenAI's own constants appear by full name. Loads in about 30 s
where importing the module's 14,695-module closure did not finish in 30 minutes on 2 cores.

Lean trap (module system, Lean 4.34): the PUBLIC `.olean` of a `module` file stores every theorem as an
`axiomInfo` (statement only); the proofs are in `<Mod>.olean.private`. So the kind printed from the public file
says `axiom` for theorems; `#olean_kinds "<path>.private"` prints the real kinds (run 2026-12-20T1227Z: RADCOM.main,
.independent, .lower are `theorem` there). Reading a `.olean.private` alone crashed Lean (exit 139), so types are read from the
public file and `#olean_kinds` reads the public file first. A kind read from a public `.olean` is never evidence of an
axiom; the replay's axiom walk (full environment) is. -/
open Lean Elab Command Meta

elab "#olean_types " path:str names:str* : command => do
  let (md, _) ← readModuleData path.getString
  let wanted := names.map (·.getString)
  for ci in md.constants do
    let n := ci.name.toString
    if wanted.any (fun w => n == w || (w.endsWith "*" && n.startsWith (w.dropEnd 1).toString)) then
      let t ← liftTermElabM <| withOptions (fun o => o.setBool `pp.funBinderTypes true) <| ppExpr ci.type
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
      logInfo m!"{kind} {n} : {t}"
      match ci with
      | .defnInfo d =>
        let v ← liftTermElabM <| withOptions (fun o => o.setBool `pp.funBinderTypes true) <| ppExpr d.value
        logInfo m!"  := {v}"
      | _ => pure ()

elab "#olean_names " path:str : command => do
  let (md, _) ← readModuleData path.getString
  let ns := md.constants.filterMap fun ci => if ci.name.isInternalDetail then none else some ci.name.toString
  logInfo m!"{ns.toList}"

elab "#olean_kinds " path:str : command => do
  -- reading a `.olean.private` alone crashed Lean (exit 139); reading the public file first, as here, did not
  let _ ← readModuleData ((path.getString.dropEnd 8).toString)
  let (md, _) ← readModuleData path.getString
  for ci in md.constants do
    if !ci.name.isInternalDetail then
      let k := match ci with | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .defnInfo _ => "def" | _ => "other"
      logInfo m!"{k} {ci.name}"
