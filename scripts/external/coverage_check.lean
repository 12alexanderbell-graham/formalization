/-
Statement-level coverage of blind readings by closures (run 2026-12-09T2228Z, annex LIV; EXTERNAL_CONCLUSIONS
section 5 item 4). `scripts/external/replay.sh` runs it after building a line's Readings/Closure modules, and its
count decides whether the line prints "coverage ... COMPLETE" (coverage.py's text match remains a cross-check: it
counted a bridge-conditional theorem, a refutation, a sorry'd closure, a comment and a docstring as "closed").

  import <Readings modules> <Closure modules> CoverageCheck
  #closure_coverage <challenge module> <verified target theorems>

A reading claim is a theorem of a module whose name starts with `Readings` and whose proof uses `sorryAx`.
It is CLOSED by a theorem `c` of a module whose name starts with `Closure` when
  * c's statement, after peeling non-dependent hypotheses each of which is the statement of a frozen
    theorem (of a module named in the command's arguments, or a theorem named there: the replay passes its
    challenge module and verified targets; with no arguments, any `ComparatorChallenges*` module; this is the
    frozen ⇒ reading direction), is the claim's statement, or a conjunction having it as a conjunct, or `F ↔ claim`/`claim ↔ F`
    with F such a statement (F is checked like a peeled hypothesis; an `X ↔ claim` with X not frozen is CONDITIONAL on X) (compared by `isDefEq` with fresh universe metavariables, reducible
    transparency first, then default with a heartbeat cap), and
  * c depends on no `sorryAx`.
Every other mention is reported: CONDITIONAL (a remaining hypothesis that is not a frozen statement: a bridge
Prop), SORRY (the matching closure uses `sorryAx`). Comments and docstrings are invisible here, and so is a
refutation `¬ claim` (it does not match).
-/
import Lean
open Lean Meta Elab Command

namespace CoverageCheck

def modOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?
  | none => some `_current

def startsWith (m : Name) (p : String) : Bool := m.toString.startsWith p

/-- Does `n` reach `sorryAx` through declarations of `Readings*`/`Closure*` modules (or the current file)?
Declarations of other modules (Mathlib, the frozen challenge, the solution) are leaves: the replay checks
their axioms separately, and a frozen theorem used directly is the frozen ⇒ reading direction. -/
def usesSorryWithin (env : Environment) (own? : Name → Bool) (n : Name) (leaf : Name → Bool := fun _ => false) :
    Bool := Id.run do
  let mut seen : NameSet := {}
  let mut work : List Name := [n]
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | m :: rest =>
      work := rest
      if seen.contains m then continue
      seen := seen.insert m
      if m == ``sorryAx then return true
      if m != n && leaf m then continue
      let own := match modOf env m with
        | some md => own? md
        | none => false
      if m != n && !own then continue
      match env.find? m with
      | some (.thmInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      | some (.defnInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      -- red team (caseA): an opaque's value and an axiom of a program module count too (the replay's axiom
      -- gate also catches them; this keeps the printed count right on its own)
      | some (.opaqueInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      | some (.axiomInfo _) => return true
      | some ci => work := ci.type.getUsedConstants.toList ++ work
      | none => pure ()
  return false

/-- Like `module_axioms.lean`: follow EVERY declaration (all modules, opaque values and constructors included),
`leaf` names excepted; true iff some reachable axiom is not one of the standard three. Used for the theorems of a
challenge module that are not verified targets (red team of run 2026-12-10T0028Z, `caseC`: a non-target helper
proved from a sorry'd theorem of ANOTHER challenge module was taken as frozen). -/
def usesNonStd (env : Environment) (leaf : Name → Bool) (n : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut work : List Name := [n]
  while !work.isEmpty do
    match work with
    | [] => pure ()
    | m :: rest =>
      work := rest
      if seen.contains m then continue
      seen := seen.insert m
      if m != n && leaf m then continue
      match env.find? m with
      | some (.axiomInfo _) =>
        unless m == ``propext || m == ``Classical.choice || m == ``Quot.sound do return true
      | some (.thmInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      | some (.defnInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      | some (.opaqueInfo v) => work := v.value.getUsedConstants.toList ++ v.type.getUsedConstants.toList ++ work
      | some (.inductInfo v) => work := v.ctors ++ v.type.getUsedConstants.toList ++ work
      | some ci => work := ci.type.getUsedConstants.toList ++ work
      | none => pure ()
  return false

def usesSorry (env : Environment) (n : Name) : Bool :=
  usesSorryWithin env (fun md => startsWith md "Readings" || startsWith md "Closure" || md == `_current) n

/-- For closures: also walk challenge modules, the verified targets being leaves (red team of run
2026-12-10T0028Z, caseA L1/L2: a closure that USES a sorry'd non-target helper or another line's target in its
proof was counted closed; the replay's axiom gate stops such a line, this keeps the printed count right). -/
def closureUsesSorry (env : Environment) (leaf : Name → Bool) (n : Name) : Bool :=
  usesSorryWithin env (fun md => startsWith md "Readings" || startsWith md "Closure" || md == `_current
    || startsWith md "ComparatorChallenges") n leaf

/-- Instantiate a constant's universe parameters with fresh metavariables. -/
def freshType (ci : ConstantInfo) : MetaM Expr := do
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  return ci.type.instantiateLevelParams ci.levelParams us

/-- Unfold a head constant declared in a `Readings*`/`Closure*` module (an alias such as
`def A_Stmt : Prop := …` checked `A_Stmt = type_of% @X := rfl`), repeatedly. Terminates: the kernel's
definitions are acyclic, so each step replaces a constant by a body that cannot mention it. -/
partial def unfoldHead (env : Environment) (e : Expr) : Expr :=
  match e.getAppFn with
  | .const c us =>
    match env.find? c, modOf env c with
    | some (.defnInfo v), some md =>
      if startsWith md "Readings" || startsWith md "Closure" || md == `_current then
        unfoldHead env ((v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs)
      else e
    | _, _ => e
  | _ => e

/-- `unfoldHead`, then the same along the spine of `∀` binders (bodies only; binder types are left as they
are, identically on both sides of a comparison). Run 2026-12-10T0028Z (annex LIV): the first statement-level
re-replay of O157 (O-heisenberg-ab, 48431766558) counted `ClosureH.B_translation_proved :
∀ d ℓ x A, B_transl_Stmt d ℓ x A` as not closing `ReaderHB.reading_translation` (its type is
`∀ d twoS x A, ∃ C, …`, the alias body), because only the head of the whole type was unfolded, and the head of
a `∀` is no constant. Control `runs/2026-12-10T0028Z/coverage/` (R1, R6, R7 closed only this way; R5 a
near-miss alias that must stay NOT CLOSED). -/
partial def unfoldAlias (env : Environment) (e : Expr) : Expr :=
  match unfoldHead env e with
  | .forallE n d b bi => .forallE n d (unfoldAlias env b) bi
  | e' => e'

/-- Equality up to universe metavariables and reducible unfolding, after unfolding program aliases.
No default-transparency unfolding: a closure states the reading by `type_of%`, so its type is the
reading's type syntactically; anything further is not counted. -/
def defEqCapped (a b : Expr) : MetaM Bool := do
  let env ← getEnv
  let s ← saveState
  -- `isDefEq` POSTPONES level constraints it cannot solve yet (`max 1 ?v =?= u`) and returns true, and
  -- `withNewMCtxDepth` drops them on exit: every postponed constraint must be solved here (red team of run
  -- 2026-12-10T0028Z, `runs/2026-12-10T0028Z/redteam/caseU`: a closure at `Sort (max 1 v)` "closed" a claim stated
  -- for every `Sort u` and false at u = 0; control R16).
  -- Run 2026-12-25T0627Z (annex LIV): `try … catch` does not catch a heartbeat timeout (a runtime exception), so ONE
  -- pathological candidate (a `whnf` timeout while comparing reader B's Ш claim of O176 with a closure theorem over
  -- the lowered curve) aborted the whole `#closure_coverage` command and no later claim was counted. Each comparison
  -- now gets its own heartbeat budget (`withCurrHeartbeats`) and a timeout counts as no match (never as a match).
  let r ← tryCatchRuntimeEx (Core.withCurrHeartbeats (withReducible (do
      if ← isDefEq (unfoldAlias env a) (unfoldAlias env b) then processPostponed (mayPostpone := false)
      else pure false)))
    (fun _ => pure false)
  unless r do s.restore
  return r

/-- Every node of the conjunction tree of `e`, the whole of `e` first (run 2026-12-10T0028Z, annex LIV: the
leaves alone missed a claim that is itself a conjunction once program aliases are unfolded: O123's
`ReaderC.reading_thm1_1_hyperbolic : IsHyperbolic pFun 20 eVec`, `IsHyperbolic` a reading `def` whose body is
a conjunction, closed by `closure_C_hyperbolic : type_of% @…` and reported NOT CLOSED by 48441339350). -/
partial def conjuncts (e : Expr) : List Expr :=
  match e.and? with
  | some (a, b) => e :: (conjuncts a ++ conjuncts b)
  | none => [e]

end CoverageCheck

syntax (name := closureCoverage) "#closure_coverage" (ppSpace ident)* (" | " (ppSpace ident)*)? : command

/- `#closure_coverage A B ...`: frozen statements a closure may assume are the theorems of every module named
among the arguments and every theorem named among them (the replay passes its challenge module and its
verified target theorems only: a theorem of ANOTHER line's challenge is proved on that line, not this one, so a
closure assuming it is conditional here). With no arguments: the theorems of `ComparatorChallenges*` modules. -/
open CoverageCheck in
elab_rules : command
  | `(#closure_coverage $xs* $[| $ts*]?) => do
  let env ← getEnv
  -- Run 2026-12-25T1027Z (annex LIV): `#closure_coverage A B … | M₁ M₂` names Readings modules that the line imports
  -- only as TOOLS (another line's reading that its closures need to compile: O-shaav-univ imports `Readings.FFBSDA`
  -- through the FFUniv universe chain). Their claims belong to their own line and are not counted here; each tool is
  -- reported (`COVTOOL`, with the number of claims left out; a tool not imported in this environment is reported as
  -- such), a tool name that is not a `Readings*` module name is an error, and check_manifest.py refuses a tool that is not a Readings module of another challenge's line (so a line
  -- cannot hide its own reading). Before this, O-shaav-univ's count was 1/4 for one ShaAV claim (control T1-T3).
  let tools : Array Name := match ts with
    | some t => t.map (·.getId)
    | none => #[]
  for t in tools do
    unless startsWith t "Readings" do
      throwError "#closure_coverage: tool {t} is not a Readings* module"
    -- replay.sh's split environments (one per Closure or Readings module) need not import every tool
    unless env.header.moduleNames.contains t do
      logInfo m!"COVTOOL {t}: not imported in this environment"
  let mut claims : Array Name := #[]
  let mut frozen : Array Name := #[]
  let args : Array Name := xs.map (·.getId)
  -- a name among the arguments is frozen only if the declaration carrying it is not a program declaration (red
  -- team of run 2026-12-10T0028Z, `caseS`: a Readings module declared a theorem with the target's name while the
  -- challenge was not imported; replay.sh now also imports the challenge module)
  let prog (md : Name) : Bool := startsWith md "Readings" || startsWith md "Closure" || md == `_current
  let isProg (n : Name) : Bool := prog ((modOf env n).getD `_current)
  for a in args do
    if let some (.thmInfo _) := env.find? a then
      unless isProg a do frozen := frozen.push a
  let targetLeaf : Name → Bool := fun m => args.contains m && !isProg m
  let mut closures : Array Name := #[]
  -- theorems of OTHER challenge modules (a family's other lines verify them): a closure that assumes only such
  -- statements is reported ELSEWHERE, never closed here; coverage_sweep.py closes it at family level when each
  -- named theorem is a target of a line of the same family (run 2026-12-10T0028Z: O4's bounds readings on
  -- O-plane7 assume `no_proper_five_coloring`, the target of O-plane5)
  let mut elsewhere : Array Name := #[]
  -- only the modules that matter: Readings*, Closure*, ComparatorChallenges*, OAI* (never all of Mathlib)
  let mods := env.header.moduleNames
  for i in [0:mods.size] do
    let m := mods[i]!
    if tools.contains m then
      let mut nTool : Nat := 0
      for n in env.header.moduleData[i]!.constNames do
        if let some (.thmInfo _) := env.find? n then
          unless ((privateToUserName? n).getD n).isInternal do
            if usesSorry env n then nTool := nTool + 1
      logInfo m!"COVTOOL {m}: imported as a tool, {nTool} sorry'd claims of its own line not counted here"
      continue
    let kind := if startsWith m "Readings" then 0 else if startsWith m "Closure" then 1
      else if args.contains m || (args.isEmpty && startsWith m "ComparatorChallenges") then 2 else 3
    if kind == 3 then
      if startsWith m "ComparatorChallenges" then
        for n in env.header.moduleData[i]!.constNames do
          if let some (.thmInfo _) := env.find? n then
            unless n.isInternal do elsewhere := elsewhere.push n
      continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      -- a `private` declaration's name is internal; judge it by its user-facing name (red team, caseA/caseN)
      if ((privateToUserName? n).getD n).isInternal then continue
      if kind == 0 then
        -- claims: sorry'd theorems, and (red team, caseA) Prop-valued axioms and sorry'd Prop-valued defs/opaques,
        -- which the count used to omit, so a reading could read COMPLETE with a claim never counted
        let isPropTy ← liftTermElabM do
          try Meta.isProp ci.type catch _ => pure false
        match ci with
        | .thmInfo _ => if usesSorry env n then claims := claims.push n
        | .axiomInfo _ => if isPropTy then claims := claims.push n
        | .defnInfo _ | .opaqueInfo _ => if isPropTy && usesSorry env n then claims := claims.push n
        | _ => pure ()
        continue
      unless ci matches .thmInfo _ do continue
      if kind == 1 then closures := closures.push n
      -- a theorem of the challenge module that is not a verified target is frozen only if it is proved there
      -- without `sorry` (run 2026-12-10T0028Z, annex LIV: the replay verifies the TARGETS' proofs; a sorry'd
      -- helper statement of a challenge is not a proved statement, so a closure assuming it is CONDITIONAL)
      else if (args.contains n && !isProg n) || !(usesNonStd env targetLeaf n) then
        frozen := frozen.push n
  logInfo m!"COVERAGE input: {claims.size} reading claims, {closures.size} closure theorems, {frozen.size} frozen/outside theorems"
  -- Run 2026-12-16T2027Z (annex LIV): the module each claim is declared in, so coverage_merge.py can tell one claim
  -- seen from two environments (a Readings module importing another, O167 `Readings.LangPinned`) from two different
  -- claims with one name (O-cooklevin's clash); the prefix is not "COVERAGE", so no count parser reads it.
  for x in claims do
    logInfo m!"COVCLAIM {x} {(modOf env x).getD `unknown}"
  let mut nClosed := 0
  for x in claims.qsort (·.toString < ·.toString) do
    let xi := (env.find? x).get!
    let res ← liftTermElabM do
      let mut closedBy : Option Name := none
      let mut notes : Array String := #[]
      for c in closures do
        let ci := (env.find? c).get!
        -- The claim's universe parameters stay RIGID (a closure must prove it at every universe, as stated);
        -- the closure's and the frozen statements' are fresh metavariables (a universe-polymorphic theorem
        -- may be specialised). Run 2026-12-10T0028Z (annex LIV): both sides used to get fresh metavariables,
        -- so a closure proved only at `Type 0` closed a claim stated for every universe (control R12).
        let attempt (rigid : Bool) : TermElabM (Bool × Array Expr × Array Name) := withNewMCtxDepth do
          let xt ← if rigid then pure xi.type else freshType xi
          let ct ← freshType ci
          -- peel non-dependent hypotheses one at a time, testing the match at every stage (a reading
          -- may itself be an implication)
          -- unfold program aliases along the spine first, so a closure stated as `X_Stmt` with
          -- `def X_Stmt := A ∧ B` exposes its conjuncts and its `∀`/`→` binders (run 2026-12-10T0028Z)
          let mut t := unfoldAlias (← getEnv) ct
          let mut hyps : Array Expr := #[]
          let mut hit := false
          repeat
            for leaf in conjuncts t do
              if ← defEqCapped leaf xt then hit := true; break
            unless hit do
              -- `F ↔ claim` closes the claim only when F is itself a frozen statement: the other side is
              -- recorded as a needed hypothesis and checked against the frozen ones below like any other.
              -- Run 2026-12-10T0028Z (annex LIV): until then ANY `X ↔ claim` closed the claim (O-diluted-abc:
              -- `ClosureD.B_iff_C : B_Stmt ↔ C_Stmt` reported as closing reader C; control R10).
              if let some (l, r) := t.iff? then
                if ← defEqCapped r xt then hit := true; hyps := hyps.push l
                else if ← defEqCapped l xt then hit := true; hyps := hyps.push r
            if hit then break
            match t with
            | .forallE _ d b _ =>
              if b.hasLooseBVars then break
              hyps := hyps.push d
              t := b
            | _ => break
          let mut residual : Array Expr := #[]
          let mut via : Array Name := #[]
          if hit then
            for d in hyps do
              let mut isFrozen := false
              for f in frozen do
                let ft ← freshType (env.find? f).get!
                if ← defEqCapped d ft then isFrozen := true; break
              unless isFrozen do
                let mut other : Option Name := none
                for f in elsewhere do
                  let ft ← freshType (env.find? f).get!
                  if ← defEqCapped d ft then other := some f; break
                match other with
                | some f => via := via.push f
                | none => residual := residual.push d
          return (hit, residual, via)
        let (hit, residual, via) ← attempt true
        if !hit && !xi.levelParams.isEmpty then
          let (hit', residual', via') ← attempt false
          if hit' && residual'.isEmpty && via'.isEmpty && !closureUsesSorry env targetLeaf c then
            notes := notes.push s!"UNIVERSE-SPECIALIZED {c} (proves the claim only at particular universes)"
          -- Run 2026-12-23T2027Z (annex LIV): a closure proved only at particular universes AND assuming a bridge
          -- was reported as no mention at all (`NOT CLOSED ... []`: O176 Tate reader B's `closure_B_integral`),
          -- so a conditional closure was invisible on the coverage line. Report it (control R18).
          else if hit' && !residual'.isEmpty && !closureUsesSorry env targetLeaf c then
            notes := notes.push s!"UNIVERSE-SPECIALIZED CONDITIONAL {c} on {← residual'.mapM fun e => do return toString (← ppExpr e)}"
        if hit then
          if !residual.isEmpty then
            notes := notes.push s!"CONDITIONAL {c} on {← residual.mapM fun e => do return toString (← ppExpr e)}"
          else if !via.isEmpty then
            unless closureUsesSorry env targetLeaf c do notes := notes.push s!"ELSEWHERE {c} on {via.toList}"
          else if closureUsesSorry env targetLeaf c then
            notes := notes.push s!"SORRY {c}"
          else
            closedBy := some c
            break
      return (closedBy, notes)
    match res with
    | (some c, _) =>
      nClosed := nClosed + 1
      logInfo m!"COVERAGE closed     {x}  by {c}"
    | (none, notes) =>
      -- Run 2026-12-19T0827Z (annex LIV): one physical line per claim. `{notes.toList}` let the message printer wrap a
      -- long note list (and `ppExpr` strings carry their own line breaks), and every line-based reader of these lines
      -- (`coverage_merge.py`, `coverage_sweep.py`, `done_audit.py`) kept only the first physical line: on O-qrh-hecke
      -- (replay 50469321226) the merged count dropped all six ELSEWHERE notes, so the family-level sweep could not close
      -- the claims. Same text, no line breaks.
      let one := fun (s : String) => s.replace "\n" " "
      logInfo m!"COVERAGE NOT CLOSED {x}  [{", ".intercalate (notes.toList.map one)}]"
  logInfo m!"COVERAGE {nClosed}/{claims.size} reading claims closed (statement level)"
