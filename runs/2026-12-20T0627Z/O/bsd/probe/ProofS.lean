import OAI.NumberTheory.ShaAV.Comparator
set_option pp.proofs true
set_option pp.proofs.withType false
#print SAV.AbVar.finite_tateShafarevich
open Lean Meta Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let env ← getEnv
  let some ci := env.find? `SAV.AbVar.finite_tateShafarevich | throwError "x"
  let some v := ci.value? | throwError "no value"
  let cs := v.getUsedConstants.filter (fun n => (`OAI).isPrefixOf n || (`SAV).isPrefixOf n)
  logInfo m!"direct OAI/SAV constants in the proof: {cs}"
