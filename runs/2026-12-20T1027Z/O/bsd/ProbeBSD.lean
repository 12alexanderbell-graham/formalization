import OAI.NumberTheory.BSD.WeakBSD
open Lean Elab Command
elab "#lib_probe_types " root:str qs:str* : command => do
  let env ← getEnv
  let qs := qs.map (·.getString)
  logInfo m!"== query {qs}"
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith root.getString && !n.isInternalDetail then
      let used := ci.type.getUsedConstants.map (·.toString)
      if qs.all (fun q => used.any (fun u => u == q || u.endsWith ("." ++ q))) then
        let t ← liftTermElabM <| Meta.ppExpr ci.type
        logInfo m!"{n} : {t}"
#lib_probe_types "OAI" "WeierstrassCurve.Affine.Point" "AddGroup.FG"
#lib_probe_types "OAI" "WeierstrassCurve.Affine.Point" "AddMonoid.FG"
#lib_probe_types "OAI" "WeierstrassCurve.Affine.Point" "Module.Finite"
#lib_probe_types "OAI" "WeierstrassCurve.Affine.Point" "Module.finrank"
#lib_probe_types "OAI" "WeierstrassCurve.Affine.Point" "Module.rank"
#lib_probe_types "OAI" "WeierstrassCurve.LFunction"
#lib_probe_types "OAI" "WeierstrassCurve.LSeries"
#lib_probe_types "OAI" "LSeriesSummable" "WeierstrassCurve"
#lib_probe_types "OAI" "WeierstrassCurve" "Real.sqrt"
#lib_probe_types "OAI" "Meromorphic" "WeierstrassCurve"
#lib_probe_types "OAI" "meromorphicOrderAt"
#lib_probe_types "OAI" "Differentiable" "WeierstrassCurve"
