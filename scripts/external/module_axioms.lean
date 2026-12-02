/-
`lake env lean --run scripts/external/module_axioms.lean <Module> [<frozen target> ...]`

Prints the axioms of EVERY declaration (theorem, definition, opaque; not compiler auxiliaries)
declared in `<Module>`, in the format `check_axioms.py` reads:
  'n' depends on axioms: [a, b]      or      'n' does not depend on any axioms
followed, when it applies, by `'n' uses frozen targets: [t, ...]`, and a final count. Exit 1 if a
declaration uses an axiom outside propext, Classical.choice, Quot.sound (`sorryAx` included), if the
module declares an `axiom` itself, or if the module declares nothing.

Frozen targets: the theorems named on the replay's manifest line. In the replay project the module
importing the challenge sees each target as the CHALLENGE's declaration, whose proof is `sorry`;
`compare_decls.lean` has already checked that the solution proves the identical statement with
standard axioms. So a target is a leaf here: its statement is used, its (challenge) proof is not
followed, and every use is printed. Any other challenge theorem (e.g. a second challenge of the
family imported with `@Module`, not verified on this line) is followed and its `sorryAx` fails.

Why (run 2026-12-02T0028Z, annex LIV): replay.sh checked a closure module only through the
`#print axioms` lines its author wrote. A helper module with none failed (O66 `Closure.Common`, run
46061024348), a module printing some theorems and not others would have passed the rest unchecked,
and a closure instantiated with the frozen theorem's name failed on the challenge's `sorry` although
the solution's proof of that statement is verified on the same line (O-hochschild, O-kadisonkastler,
O-turing, O-elliott-*, runs 46036227396, 46043664762). The gate now enumerates the module's
declarations itself and treats exactly the verified targets as leaves.
-/
import Lean
open Lean

/-- Axioms reachable from `c`, not descending into `skip`; also the members of `skip` reached. -/
def collectWithLeaves (env : Environment) (skip : NameSet) (own : Option ModuleIdx) (c : Name) :
    Array Name × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut work : List Name := [c]
  let mut axs : Array Name := #[]
  let mut frozen : Array Name := #[]
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | n :: rest =>
      work := rest
      if seen.contains n then continue
      seen := seen.insert n
      -- a leaf only if declared outside the module under check (a same-named declaration of the
      -- module itself is checked as its own entry)
      if n != c && skip.contains n && env.getModuleIdxFor? n != own then
        frozen := frozen.push n
        continue
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut deps := ci.type.getUsedConstants.toList
        match ci with
        | .axiomInfo _ => axs := axs.push n
        | .defnInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .thmInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .inductInfo v => deps := deps ++ v.ctors
        | _ => pure ()
        work := deps ++ work
  return (axs, frozen)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | m :: targets =>
    let m := m.toName
    let skip : NameSet := targets.foldl (fun s t => s.insert t.toName) {}
    let env ← importModules #[{ module := m }] {} (trustLevel := 1024)
    let some idx := env.getModuleIdx? m | IO.eprintln s!"module {m} not found"; return 2
    let std := [``propext, ``Classical.choice, ``Quot.sound]
    let mut n := 0
    let mut bad := 0
    for (c, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? c != some idx then continue
      match ci with
      | .axiomInfo _ => IO.println s!"AXIOM DECLARED {c}"; bad := bad + 1; continue
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => pure ()
      | _ => continue
      if c.isInternalDetail then continue
      n := n + 1
      let (axs, frozen) := collectWithLeaves env skip (some idx) c
      if axs.isEmpty then
        IO.println s!"'{c}' does not depend on any axioms"
      else
        IO.println s!"'{c}' depends on axioms: {axs.toList}"
        let extra := axs.toList.filter fun a => !(std.contains a)
        if extra.length != 0 then IO.println s!"NON-STANDARD AXIOMS {c}: {extra}"; bad := bad + 1
      if !frozen.isEmpty then IO.println s!"'{c}' uses frozen targets: {frozen.toList}"
    IO.println s!"module {m}: {n} declarations checked, {bad} non-standard"
    return (if bad == 0 && n > 0 then 0 else 1)
  | _ => IO.eprintln "usage: module_axioms <Module> [<frozen target> ...]"; return 2
