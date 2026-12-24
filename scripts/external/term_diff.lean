/-
Term-by-term comparison of a hypothesis's type with the goal (run 2026-12-24T1827Z, annex LIV).
Use when `exact h` is killed (exit 137) or slow although the elaborator accepts it: paste this block into the
module after its imports (it needs only `Lean`), then in the proof write `have key := …` and `show_diff key; sorry`.
It prints up to 40 places where the two terms differ (heads of the differing subterms; proofs are compared by their
types) and `NDIFFS n`. Run 2026-12-24T1827Z found with it that the kernel-killed check differed only by
`ReaderFFBSDB.Ksep D` against `SeparableClosure D.K`. Diagnosis only: never left in a committed closure module.
To tell a kernel blow-up from an elaboration one, compile once with `set_option debug.skipKernelTC true in` on the
declaration (also diagnosis only).
-/
open Lean Meta Elab Tactic in
partial def diffs (a b : Expr) (acc : IO.Ref (Array (Expr × Expr))) : MetaM Unit := do
  if a == b then return
  if (← acc.get).size ≥ 40 then return
  if (← isProp (← inferType a)) then
    let ta ← instantiateMVars (← inferType a); let tb ← instantiateMVars (← inferType b)
    if ta != tb then (acc.modify (·.push (mkStrLit "PROOF", mkStrLit "PROOF"))); diffs ta tb acc
    return
  if a.getAppFn.isConst && b.getAppFn.isConst && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    let as := a.getAppArgs; let bs := b.getAppArgs
    for k in [:as.size] do
      diffs as[k]! bs[k]! acc
    return
  if a.isApp && b.isApp && a.getAppNumArgs == b.getAppNumArgs && a.getAppFn == b.getAppFn then
    for k in [:a.getAppNumArgs] do diffs a.getAppArgs[k]! b.getAppArgs[k]! acc
    return
  match a, b with
  | .lam _ t1 b1 _, .lam _ t2 b2 _ => diffs t1 t2 acc; diffs b1 b2 acc
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => diffs t1 t2 acc; diffs b1 b2 acc
  | .mdata _ a', _ => diffs a' b acc
  | _, .mdata _ b' => diffs a b' acc
  | _, _ => acc.modify (·.push (a, b))

open Lean Meta Elab Tactic in
elab "show_diff" h:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let ld ← getLocalDeclFromUserName h.getId
  let t ← instantiateMVars ld.type
  let acc ← IO.mkRef #[]
  diffs t g acc
  for (a, b) in ← acc.get do
    logInfo m!"DIFF KEYHEAD {a.getAppFn} GOALHEAD {b.getAppFn}"
  logInfo m!"NDIFFS {(← acc.get).size}"

