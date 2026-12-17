import Closure.SuperstringAB
open Lean Meta Elab Command

/-- Every constant reachable from `n` whose own type or value mentions `sorryAx` (theorem values included:
`value? (allowOpaque := true)`); control for `#print axioms` (run 2026-12-17T2027Z; reused by run 2026-12-17T2227Z). -/
partial def sorrySources (n : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut stack : Array Name := #[n]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let refs := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
    if refs.contains ``sorryAx then out := out.push c
    for r in refs do
      unless seen.contains r do stack := stack.push r
  return out

elab "#sorry_sources " id:ident : command => do
  let srcs ← sorrySources id.getId
  logInfo m!"sorry sources of {id.getId}: {srcs}"

#sorry_sources SuperstringAB.A.closure_A_reading
#sorry_sources SuperstringAB.B.closure_B_reading
-- planted control: must list `ctlSorry`
theorem ctlSorry : (1 : ℕ) = 2 := sorry
#sorry_sources ctlSorry
