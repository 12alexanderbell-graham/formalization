/-
`lake env lean --run scripts/external/decl_targets.lean <Module> <frozen target> [<frozen target> ...]`

For every declaration of `<Module>` that has a source range, prints one tab-separated line
  <name> <first line> <last line> <targets reached, comma-separated or ->
where "targets reached" are the given frozen theorems used by the declaration, directly or through other
declarations of the same module (auxiliary `_proof_`/`match_` declarations included). Used by
`split_closure.py`.

Why (run 2026-12-03T1228Z, annex LIV): a family with two comparator challenges is replayed on two manifest
lines, and `module_axioms.lean` treats only the line's own targets as leaves, so a closure module that uses
both challenges' frozen theorems fails on either line (the other challenge's `sorry`). Writers wrote one
closure per family (O144-O146: talagrand, percolation, diskmax), and runs split them by hand (crouzeix,
ryser). This prints the exact split.
-/
import Lean
open Lean

def reach (env : Environment) (own : ModuleIdx) (targets : NameSet) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work : List Name := [c]
  let mut hit : NameSet := {}
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | n :: rest =>
      work := rest
      if seen.contains n then continue
      seen := seen.insert n
      if targets.contains n then
        hit := hit.insert n
        continue
      if n != c && env.getModuleIdxFor? n != some own then continue
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut deps := ci.type.getUsedConstants.toList
        match ci with
        | .defnInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .thmInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .inductInfo v => deps := deps ++ v.ctors
        | _ => pure ()
        work := deps ++ work
  return hit

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | m :: ts =>
    let m := m.toName
    let targets : NameSet := ts.foldl (fun s t => s.insert t.toName) {}
    let env ← importModules #[{ module := m }] {} (trustLevel := 1024)
    let some idx := env.getModuleIdx? m | IO.eprintln s!"module {m} not found"; return 2
    for (c, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? c != some idx then continue
      match declRangeExt.find? env c with
      | none => pure ()
      | some r =>
        let hit := (reach env idx targets c).toList.map toString
        let h := if hit.isEmpty then "-" else ",".intercalate hit
        IO.println s!"{c}\t{r.range.pos.line}\t{r.range.endPos.line}\t{h}"
    return 0
  | _ => IO.eprintln "usage: decl_targets.lean <Module> <target> ..."; return 2
