import Lean
open Lean

/-- Fresh-kernel replay of exactly the dependency closure of the target theorem(s). -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := #[{ module := `OAI.Geometry.SmoothPoincare : Import }, { module := `Mathlib.Geometry.Manifold.Diffeomorph : Import }]
  let env ← importModules mods {} (trustLevel := 0) (level := .private)
  let roots : List Name := args.map String.toName
  let mut seen : NameSet := {}
  let mut work : Array Name := roots.toArray
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut unsafeOrPartial : Array Name := #[]
  while h : work.size > 0 do
    let c := work.back
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throw <| IO.userError s!"missing {c}"
    if ci.isUnsafe || ci.isPartial then unsafeOrPartial := unsafeOrPartial.push c
    m := m.insert c ci
    let mut es : Array Expr := #[ci.type]
    match ci with
    | .thmInfo v => es := es.push v.value
    | .defnInfo v => es := es.push v.value
    | .opaqueInfo v => es := es.push v.value
    | .inductInfo v => work := work ++ v.ctors.toArray ++ v.all.toArray; work := work.push (c ++ `rec)
    | .ctorInfo v => work := work.push v.induct
    | .recInfo v => work := work ++ v.all.toArray
    | _ => pure ()
    for e in es do
      for d in e.getUsedConstants do
        unless seen.contains d do work := work.push d
  IO.println s!"closure: {m.size} constants; unsafe/partial reached: {unsafeOrPartial.toList.take 10}"
  let t0 ← IO.monoMsNow
  let fresh ← mkEmptyEnvironment
  let kenv ← fresh.toKernelEnv.replay m
  let t1 ← IO.monoMsNow
  IO.println s!"kernel replay into a fresh environment: OK in {(t1 - t0) / 1000} s"
  for r in roots do
    match kenv.find? r, env.find? r with
    | some a, some b => IO.println s!"{r}: present after replay; type identical to imported: {a.type == b.type}; kind thm: {a matches .thmInfo _}"
    | _, _ => IO.println s!"{r}: MISSING after replay"
  return 0
