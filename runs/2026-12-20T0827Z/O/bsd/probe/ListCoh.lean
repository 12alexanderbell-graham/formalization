import OAI.NumberTheory.ShaCohomology
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `OAI.NumberTheory.ShaCohomology | throwError "no module"
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then
      out := out.push n
  out := out.qsort (fun a b => a.toString < b.toString)
  for n in out do
    let ci := env.find? n |>.get!
    let kind := if ci.isThm then "theorem" else if ci.isDef then "def" else "other"
    let t ← liftTermElabM <| ppExpr ci.type
    logInfo m!"{kind} {n} : {t}"
