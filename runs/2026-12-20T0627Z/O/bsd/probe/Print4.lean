import ComparatorChallenges.FunctionFieldBSD
open Lean Meta Elab Command
#eval show CommandElabM Unit from liftTermElabM do
  let env ← getEnv
  let some ci := env.find? `OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer | throwError "x"
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let _ ← Meta.transform ci.type (pre := fun e => do
    let fn := e.getAppFn.constName?
    if (fn == some `OAI.ArithmeticGeometry.FunctionField.Sha || fn == some `OAI.ArithmeticGeometry.FunctionField.Curve.Completions || fn == some `OAI.ArithmeticGeometry.FunctionField.Restrictions || fn == some `OAI.ArithmeticGeometry.FunctionField.LocalPolynomials) && e.getAppNumArgs ≥ 2 then
      let a := e.getArg! 1
      let s := s!"{fn.get!}: {← ppExpr a} : {← ppExpr (← inferType a)}"
      unless (← seen.get).contains s do
        seen.modify (·.insert s); logInfo s
    return .continue)
