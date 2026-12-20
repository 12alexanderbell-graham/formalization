import ComparatorChallenges.TateDivisorsSurface
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `ComparatorChallenges.TateDivisorsSurface | throwError "no module"
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then names := names.push n
  for n in names.qsort (·.toString < ·.toString) do
    let some ci := env.find? n | continue
    let k := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .axiomInfo _ => "ax" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    logInfo m!"{k} {n}"
