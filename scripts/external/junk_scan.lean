/-
`lean --run scripts/external/junk_scan.lean <Module> <theorem> [<theorem> ...]`   (LEAN_PATH must reach <Module>;
`scripts/external/junk_scan.sh` sets it from a pin environment and a replay build)

For each frozen theorem, walks the constants of its STATEMENT through every definition that does not come from the
Lean core or Mathlib (the outside project's own definitions, unfolded: types and bodies), and prints one line per
junk-prone Mathlib operation the statement reaches:
  <theorem> TAB <operation> TAB <outside definition whose body or type uses it>
The operations are those whose value is a convention when a hypothesis fails: a limit that may not exist
(`limUnder`, `lim`), a sum that may not converge (`tsum`), a supremum of a set that may be unbounded or empty
(`sSup`, `iSup`, `sInf`, `iInf`), a derivative of a function that may not be differentiable (`deriv`, `fderiv`,
`derivWithin`, `fderivWithin`), an integral of a function that may not be integrable (`MeasureTheory.integral`),
truncations (`ENat.toNat`, `ENNReal.toReal`, `ENNReal.toNNReal`, `Real.toNNReal`), `Real.log`, `Real.sqrt`, and a
choice (`Classical.choose`, `Classical.epsilon`). Ends with `# <n> junk-prone operations reached`.

Why (run 2026-12-18T1427Z, annex LIV): OpenAI's frozen `OAI.Lech.dutta_domain` states `multiplicity D ≤
duttaMultiplicity D p F` where both are `limUnder`s. The statement itself asserts that the Dutta limit exists
(a `Tendsto` conjunct), but nothing in the statement or the release proves that the Hilbert–Samuel limit behind
`multiplicity` exists; the closure of the readers' corollary was faithful only because every reader stated
`e(R)` as a predicate ("e is the limit"). Junk values are on the fidelity checklist (XL), but for outside
statements they were found by reading definitions by hand. This lists them mechanically: for each line, the
verdict must say whether the statement asserts the existence (a `Tendsto`, `Summable`, `BddAbove`,
`Differentiable`, `Integrable` or finiteness conjunct or hypothesis), the release proves it, or neither.
Control: `scripts/external/junk_scan_control/` (a planted `limUnder` must be reported, a clean statement must
report nothing).
-/
import Lean
open Lean

def junkOps : List Name :=
  [`limUnder, `lim, `Filter.limUnder, `Filter.lim, `tsum, `sSup, `sInf, `SupSet.sSup, `InfSet.sInf, `iSup, `iInf, `deriv, `fderiv,
   `derivWithin, `fderivWithin, `MeasureTheory.integral, `ENat.toNat, `ENNReal.toReal, `ENNReal.toNNReal,
   `Real.toNNReal, `Real.log, `Real.sqrt, `Classical.choose, `Classical.epsilon]

def libraryRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
  `LeanSearchClient, `ImportGraph]

def isLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i => match env.header.moduleNames[i.toNat]? with
    | none => true
    | some m => libraryRoots.any (fun r => r.isPrefixOf m)

/-- Junk operations reached from the statement of `thm`, with the outside definition that uses each. -/
def scan (env : Environment) (thm : Name) : Array (Name × Name) := Id.run do
  let ops : NameSet := junkOps.foldl (fun s n => s.insert n) {}
  let mut seen : NameSet := {}
  let mut out : Array (Name × Name) := #[]
  let some ci := env.find? thm | return #[]
  let mut work : List (Name × Name) := ci.type.getUsedConstants.toList.map (fun c => (c, thm))
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | (n, src) :: rest =>
      work := rest
      if ops.contains n then
        if !out.contains (n, src) then out := out.push (n, src)
        continue
      if seen.contains n then continue
      seen := seen.insert n
      if isLibrary env n then continue
      match env.find? n with
      | none => pure ()
      | some c =>
        let mut deps := c.type.getUsedConstants.toList
        match c with
        | .defnInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants.toList
        | .inductInfo v => deps := deps ++ v.ctors
        | .ctorInfo v => deps := deps ++ [v.induct]
        | _ => pure ()
        work := deps.map (fun d => (d, n)) ++ work
  return out

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | m :: ts =>
    let env ← importModules #[{ module := m.toName }] {} (trustLevel := 1024)
    let mut total := 0
    for t in ts do
      if (env.find? t.toName).isNone then
        IO.eprintln s!"unknown theorem {t}"; return 2
      for (op, src) in scan env t.toName do
        IO.println s!"{t}\t{op}\t{src}"
        total := total + 1
    IO.println s!"# {total} junk-prone operations reached"
    return 0
  | _ => IO.eprintln "usage: junk_scan.lean <Module> <theorem> ..."; return 2
