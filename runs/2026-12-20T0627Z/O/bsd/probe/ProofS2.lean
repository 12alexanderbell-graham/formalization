import OAI.NumberTheory.ShaAV.Comparator
set_option pp.proofs false
#check @SAV.main
#print axioms SAV.main
open Lean Meta Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let env ← getEnv
  for nm in [`SAV.main] do
    let some ci := env.find? nm | throwError "x"
    let v := ci.value! 
    let cs := v.getUsedConstants.filter (fun n => !(`Mathlib).isPrefixOf n)
    logInfo m!"{nm} uses {cs.size} constants: {cs.toList.take 60}"
    logInfo m!"module: {env.getModuleIdxFor? nm |>.map (fun i => env.header.moduleNames[i.toNat]!)}"
