import Lean
/-!
# Function-valued keys in a reading (run 2026-12-09T0228Z, auditor; moved here and run by `compile_closure.sh` on every `Readings.*` module from run 2026-12-09T0428Z)

Why: O155 readers A, B and C wrote `Sym2.mk (u, v)` for the unordered pair; `Sym2.mk` is curried in this Mathlib, so
the term is a FUNCTION `α × α → Sym2 (α × α)` and `(edges.map fun e => Sym2.mk (e.1, e.2)).Nodup` only asks the ordered
pairs to differ. It typechecks, it reads right, run 0628Z's attack missed it, and a blind Sonnet referee told to look
for exactly this certified it (runs/2026-12-09T0228Z/O/ugcAudit/REFEREE_SONNET.md). The defect has a syntactic shape:
a duplicate-freeness or set-forming operation applied to a list of FUNCTIONS, or a constant applied to fewer explicit
arguments than its type takes inside such a key. This command reports every elaborated declaration in the given
namespaces whose body or type contains

* `List.Nodup`, `Multiset.Nodup`, `List.dedup`, `List.toFinset`, `List.eraseDups` or `Multiset.toFinset` at an
  element type that is a pi type (a function type), or
(`Finset.card` of a set of functions is left out on purpose: counting coin sequences `Fin k → Bool` is legitimate,
and the first scan flagged six such counts, all intended.)
* `Sym2.mk` applied to fewer than its two explicit arguments, or
* (UNIVSPLIT, run 2026-12-17T0427Z) a theorem universe parameter that occurs only in non-dependent hypotheses: the
  hypothesis then speaks about another universe than the conclusion (see `univSplit`).

Usage: a file `import <Readings module>` then `import FunKeys` and `#fun_keys ReaderA ReaderB ReaderC`.
Advisory, like `lint_binders.py`: a hit is a reading to read again, not a verdict.
-/
open Lean Meta Elab Command

namespace FunKeys

def keyOps : List Name :=
  [`List.Nodup, `Multiset.Nodup, `List.dedup, `List.toFinset, `List.eraseDups, `Multiset.toFinset]

/-- Number of explicit binders of a constant's type (syntactic). -/
def explicitArity (env : Environment) (c : Name) : Nat := Id.run do
  let some ci := env.find? c | return 0
  let mut t := ci.type
  let mut n := 0
  repeat
    match t with
    | .forallE _ _ b bi =>
      if bi.isExplicit then n := n + 1
      t := b
    | _ => break
  return n

/-- Report strings for one expression. -/
partial def scan (env : Environment) (e : Expr) (acc : Array String) : Array String := Id.run do
  let mut acc := acc
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const c _ := fn then
      if keyOps.contains c then
        -- the element type is the first argument
        if h : 0 < args.size then
          let α := args[0]
          if α.isForall then acc := acc.push s!"{c} at a function type `{α}`"
      if c == `Sym2.mk then
        -- Sym2.mk {α} (a b : α): 3 arguments when fully applied
        if args.size < 3 then acc := acc.push s!"Sym2.mk under-applied ({args.size - 1} of 2 explicit arguments)"
    for a in args do acc := scan env a acc
    acc := scan env fn acc
    return acc
  | .lam _ t b _ | .forallE _ t b _ => return scan env b (scan env t acc)
  | .letE _ t v b _ => return scan env b (scan env v (scan env t acc))
  | .mdata _ b | .proj _ _ b => return scan env b acc
  | _ => return acc

/-- Universe parameters of a theorem that occur ONLY in its non-dependent hypotheses (run 2026-12-17T0427Z, annex LIV).

Why: reader C of O62 wrote `theorem reading_cor_1_3 (C : ℝ) (hC : UniformCommutatorConst C) : ∀ (H : Type u) …`
with `UniformCommutatorConst` universe-polymorphic and no universe given; Lean generalized the hypothesis to its own
universe `u_2`, so the frozen reading asks for the conclusion on `Type u_1` from an estimate on `Type u_2`, although
the reader's comment says "all in one universe u". The closure at one universe is then UNIVERSE-SPECIALIZED and the
literal claim needs a transport between universes the source never asked for. Shape: a level parameter that occurs in
some hypothesis `h : P` whose bound variable the rest of the statement does not use, and nowhere else (not in any
dependent binder's type, not in the conclusion). Advisory: a hit is a reading to read again. -/
def univSplit (t : Expr) : Array Name := Id.run do
  let mut hypLevels : Array Name := #[]
  let mut otherLevels : Array Name := #[]
  let mut e := t
  repeat
    match e with
    | .forallE _ d b _ =>
      let ls := (collectLevelParams {} d).params
      if b.hasLooseBVar 0 then otherLevels := otherLevels ++ ls else hypLevels := hypLevels ++ ls
      e := b
    | .mdata _ b => e := b
    | _ => break
  otherLevels := otherLevels ++ (collectLevelParams {} e).params
  return (hypLevels.filter (fun l => !otherLevels.contains l)).toList.eraseDups.toArray

elab "#fun_keys" ns:ident* : command => do
  let env ← getEnv
  let nss := ns.map (·.getId)
  let mut hits := 0
  let mut decls := 0
  for (c, ci) in env.constants.toList do
    unless nss.any (fun n => n.isPrefixOf c) do continue
    if c.isInternal || isAuxRecursor env c || isNoConfusion env c then continue
    if ci matches .ctorInfo _ || ci matches .recInfo _ then continue
    if let .str _ s := c then
      if s ∈ ["injEq", "inj", "sizeOf_spec", "ext_iff", "ext", "noConfusionType"] then continue
    decls := decls + 1
    let mut r := scan env ci.type #[]
    if let some v := ci.value? then
      unless ci matches .thmInfo _ do r := scan env v r
    if ci matches .thmInfo _ then
      for l in univSplit ci.type do
        r := r.push s!"UNIVSPLIT universe `{l}` occurs only in hypotheses (the conclusion is at other universes)"
    for s in r.toList.eraseDups do
      hits := hits + 1
      logInfo m!"FUNKEY {c}: {s}"
  logInfo m!"fun_keys: {decls} declarations scanned, {hits} hits"

end FunKeys
