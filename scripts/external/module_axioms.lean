/-
`lake env lean --run scripts/external/module_axioms.lean <Module>`

Prints the axioms of EVERY declaration (theorem, definition, opaque, instance; not compiler
auxiliaries) declared in `<Module>`, in the format `check_axioms.py` reads:
  'n' depends on axioms: [a, b]      or      'n' does not depend on any axioms
and a final count. Exit 1 if a declaration uses an axiom outside propext, Classical.choice,
Quot.sound, or if the module declares an `axiom` itself, or if the module declares nothing.

Why (run 2026-12-02T0028Z, annex LIV): replay.sh checked a program-written closure module only
through the `#print axioms` lines that module happened to contain. A helper module with no such
line (O66 `Closure.Common`, external replay run 46061024348, three jobs `FAIL: Closure.Common
axioms`) failed although every theorem in it was standard, and a closure module that printed
the axioms of one theorem but not of another would have passed with the other unchecked. The
gate now enumerates the module's declarations itself: no line the author must remember.
-/
import Lean
open Lean Meta

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | [m] =>
    let m := m.toName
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
      let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
        { fileName := "<module_axioms>", fileMap := default } { env := env }
      if axs.isEmpty then
        IO.println s!"'{c}' does not depend on any axioms"
      else
        IO.println s!"'{c}' depends on axioms: {axs.toList}"
        let extra := axs.toList.filter fun a => !(std.contains a)
        if extra.length != 0 then IO.println s!"NON-STANDARD AXIOMS {c}: {extra}"; bad := bad + 1
    IO.println s!"module {m}: {n} declarations checked, {bad} non-standard"
    return (if bad == 0 && n > 0 then 0 else 1)
  | _ => IO.eprintln "usage: module_axioms <Module>"; return 2
