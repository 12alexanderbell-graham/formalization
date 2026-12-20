import ComparatorChallenges.FunctionFieldBSD
open OAI.ArithmeticGeometry.FunctionField
set_option pp.proofs false
#print OAI.ArithmeticGeometry.FunctionField.Adic.HQ
#print OAI.ArithmeticGeometry.FunctionField.Adic.pullQ
#print OAI.ArithmeticGeometry.FunctionField.Curve.K
#print OAI.ArithmeticGeometry.FunctionField.Curve.η
#print axioms OAI.ArithmeticGeometry.FunctionField.instHasExtEtSh
#check @OAI.ArithmeticGeometry.FunctionField.instHasExtEtSh
#check @OAI.ArithmeticGeometry.FunctionField.instHasExtZar
#check @OAI.ArithmeticGeometry.FunctionField.instIsCommMonObjOverSchemeSpecOfObj
#check @CategoryTheory.Sheaf.H
#print CategoryTheory.Sheaf.H
set_option pp.coercions.types true in
#print OAI.ArithmeticGeometry.FunctionField.LocalPolynomials
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some ci := env.find? `OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer | throwError "x"
  let ty := ci.type
  let mut seen : Std.HashSet String := {}
  for e in (ty.foldConsts #[] fun n acc => acc.push n) do
    pure ()
  -- find instance args of Curve.Completions / Curve.Generic occurrences
  let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app f a => go f (go a (if e.getAppFn.constName? == some `OAI.ArithmeticGeometry.FunctionField.Curve.Completions && e.getAppNumArgs == 2 then acc.push e else acc))
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc
  let occ := go ty #[]
  for o in occ do
    let s := toString (← liftCoreM <| (PrettyPrinter.ppExpr o).run' {} {} |>.run' {} ) 
    unless seen.contains s do
      seen := seen.insert s
      logInfo m!"Completions occurrence: {o.getAppArgs[1]!}"
