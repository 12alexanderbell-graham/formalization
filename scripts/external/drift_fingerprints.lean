/-
Pin-drift fingerprints (run 2026-12-02T0028Z, annex LIV; `validation/EXTERNAL_BLOCKERS.md`, O45 reader C).

Readers write and compile their readings against THIS repository's Mathlib; the binding replay elaborates the
same text at the outside project's pin. A Mathlib name can mean different things at the two pins
(`IsMulTorsionFree`: commuting roots here, unique roots at OpenAI's d13f23b). This script fingerprints, at one
pin, every definition a set of declarations depends on; `scripts/external/pin_drift.sh` runs it at both pins
and reports the definitions whose fingerprint differs.

  lean --run drift_fingerprints.lean collect <Module>          (at the readers' pin)
      every constant outside <Module> that a declaration of <Module> uses, transitively through the TYPES of
      everything and the VALUES of definitions (not of theorems: a proof does not change what is stated);
      prints  name <TAB> kind <TAB> fingerprint <TAB> depth (1 = used directly)
  lean --run drift_fingerprints.lean names <file> <Import> ...  (at the outside pin)
      the same fingerprint for each name listed in <file> (first column), in an environment importing the
      given modules; MISSING for a name that does not exist there.

The fingerprint is a hash of the constant's type and (for definitions) value, written here (FNV-1a over a
canonical traversal; names as strings, binder names ignored, proofs inside values hashed as their TYPE only
when they are applications of theorems, i.e. `f a b` with `f` a theorem hashes as `proof-of:<f>`), so it does
not depend on hash functions that may change between Lean versions. A difference is a place to read, not a
verdict: refactors that keep the meaning also change fingerprints.
-/
import Lean
open Lean

def fnv (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) h

def tag (h : UInt64) (t : String) : UInt64 := fnv (fnv h t) "|"

partial def fpExpr (env : Environment) (h : UInt64) : Expr → UInt64
  | .bvar i => tag h s!"b{i}"
  | .fvar _ => tag h "fvar"
  | .mvar _ => tag h "mvar"
  | .sort u => tag h s!"s{u}"
  | .const n us => tag h s!"c{n}{us}"
  | e@(.app _ _) =>
    let f := e.getAppFn
    match f with
    | .const n _ =>
      match env.find? n with
      | some (.thmInfo _) => tag h s!"proof-of:{n}"
      | _ => e.getAppArgs.foldl (fpExpr env) (fpExpr env (tag h "app") f)
    | _ => e.getAppArgs.foldl (fpExpr env) (fpExpr env (tag h "app") f)
  | .lam _ t b _ => fpExpr env (fpExpr env (tag h "lam") t) b
  | .forallE _ t b _ => fpExpr env (fpExpr env (tag h "pi") t) b
  | .letE _ t v b _ => fpExpr env (fpExpr env (fpExpr env (tag h "let") t) v) b
  | .lit (.natVal n) => tag h s!"n{n}"
  | .lit (.strVal s) => tag h s!"t{s}"
  | .mdata _ e => fpExpr env h e
  | .proj s i e => fpExpr env (tag h s!"p{s}.{i}") e

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def fingerprint (env : Environment) (ci : ConstantInfo) : UInt64 :=
  let h0 : UInt64 := 14695981039346656037
  let h := fpExpr env (tag h0 (kindOf ci)) ci.type
  match ci with
  | .defnInfo v => fpExpr env (tag h "value") v.value
  | .opaqueInfo v => fpExpr env (tag h "value") v.value
  -- a structure or class changes meaning through its fields: hash each constructor's type with it
  | .inductInfo v => v.ctors.foldl (fun h c =>
      match env.find? c with
      | some cc => fpExpr env (tag h s!"ctor{c}") cc.type
      | none => tag h s!"ctor{c}?") (tag h s!"ind{v.numParams}.{v.numIndices}")
  | _ => h

def deps (ci : ConstantInfo) : List Name :=
  let t := ci.type.getUsedConstants.toList
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants.toList
  | .opaqueInfo v => t ++ v.value.getUsedConstants.toList
  | .inductInfo v => t ++ v.ctors
  | .ctorInfo v => t ++ [v.induct]
  | _ => t

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["collect", m] =>
    let m := m.toName
    let env ← importModules #[{ module := m }] {} (trustLevel := 1024)
    let some idx := env.getModuleIdx? m | IO.eprintln s!"module {m} not found"; return 2
    -- breadth first, so each constant carries its least depth (1 = used directly by a declaration of <Module>)
    let mut layer : Array Name := #[]
    for (c, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? c == some idx then layer := layer.push c
    let mut seen : NameSet := layer.foldl (fun s c => s.insert c) {}
    let mut out : Array (Name × String × UInt64 × Nat) := #[]
    let mut depth := 0
    while !layer.isEmpty do
      let mut next : Array Name := #[]
      for n in layer do
        let some ci := env.find? n | continue
        if env.getModuleIdxFor? n != some idx then
          out := out.push (n, kindOf ci, fingerprint env ci, depth)
        -- proofs are not followed: a theorem's statement matters (its type), not its proof
        for d in (match ci with | .thmInfo _ => ci.type.getUsedConstants.toList | _ => deps ci) do
          if !seen.contains d then
            seen := seen.insert d
            next := next.push d
      layer := next
      depth := depth + 1
    for (n, k, f, d) in out.qsort (fun a b => a.1.toString < b.1.toString) do
      IO.println s!"{n}\t{k}\t{f}\t{d}"
    return 0
  | "names" :: file :: imports =>
    let env ← importModules (imports.toArray.map fun i => { module := i.toName }) {} (trustLevel := 1024)
    for line in (← IO.FS.lines file) do
      let n : String := (line.splitOn "\t").headD ""
      if n == "" then continue
      match env.find? n.toName with
      | none => IO.println s!"{n}\tMISSING\t0"
      | some ci => IO.println s!"{n}\t{kindOf ci}\t{fingerprint env ci}"
    return 0
  | _ => IO.eprintln "usage: drift_fingerprints collect <Module> | names <file> <Import>..."; return 2
