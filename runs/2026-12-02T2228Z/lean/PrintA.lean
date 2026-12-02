import Checked
open Lean Elab Command

elab "#findthm " s:str : command => do
  let env ← getEnv
  let suf := s.getString
  for (n, ci) in env.constants.toList do
    if n.toString.endsWith ("." ++ suf) && (`Checked).isPrefixOf n then
      if let .thmInfo _ := ci then logInfo m!"{n} :\n{ci.type}"

#findthm "Aviles.flatLCDM_coeffs"
#findthm "AvilesWitness.printedL0_false_at"
#findthm "AvilesWitness.printedM0_false_at"
#findthm "CPL.flatCPL_coeffs"
#findthm "CPL.printedL0_ne"
#findthm "CPLExistence.printedL0_false_at"
#findthm "FRCosmo.fR_values"
#findthm "FRCosmo.curv_derivs"
#findthm "FRCosmo.printedF0Mul_false_at"
#findthm "FRCosmo.printedF0_false_at"
#findthm "FREta.eta_ratios"
#findthm "Fidelity.cosmoCoeffCore_pins"
#findthm "Records.F1_l0"
#findthm "Records.F1_m0_agrees"
#findthm "Records.F2_toy"
#findthm "Records.F2_error"
#findthm "Records.F3_D4_LCDM"
#findthm "Records.F4_values"
#findthm "Records.F5_values"
#findthm "Records.F6_third"
#findthm "Records.F6_fourth"
#findthm "Records.F7_third"
#findthm "Records.F7_fourth"
