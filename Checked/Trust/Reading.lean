import Lean

/-!
# A headline read through a blind reader's specification (run 2026-12-02T1428Z, part 3 (a) of
`runs/2026-11-27T1028Z/README.md`)

The claims page shows, under every pinned definition a headline uses, the blind readers who wrote their own
specification of that definition from the source (`Checked/Trust/SecondReadingSpec<R>.lean`). Where a reader's
specification is not met by the program's definition (`not_meets_<d>_<R>`), the page says DISAGREES. A
disagreement about a definition need not reach every statement that uses it: reader E's critical-point condition
differs from the program's only where a derivative does not exist (`Checked/Trust/JunkImmaterial.lean`), and no
cubic isotherm above the co-volume is such a place. Whether a given headline is affected is a question about that
headline, and it has an exact form:

  `reading% thm, d, S` elaborates to `∀ P, S P → stmt[d := P]`,

where `stmt` is the statement of the constant `thm`, and `stmt[d := P]` replaces every occurrence of the constant
`d` in it by the variable `P` (no unfolding). A proof says: whatever function or predicate meets the reader's
specification `S`, the statement written with it is still proved. A reader who holds the reading `S` and reads the
headline with it is therefore not led to anything false, and this is checked by the kernel, not argued in prose.

It does not say that the two readings mean the same (adversarial review, run 2026-12-02T1428Z): the first version
asked for `stmt[d := P] ↔ stmt`, which for a proved headline is the same obligation, and was worded as "says exactly
what the headline says"; any two true statements are equivalent, so that wording claimed more than the kernel
checks. Both readings being true is what is checked; how much the reader's reading says is the reading itself.

The obligation is computed from the headline's statement, so it cannot be weakened by whoever proves it:
`scripts/trust/Claims.lean` recomputes `readingObligation` for the headline, the definition and the reader's
structure named by `not_meets_<d>_<R>`, and shows the theorem only if it is a theorem (not an axiom), uses only
the standard axioms, and its statement is syntactically that obligation. The obligation is refused when `d` does
not occur in the statement, or is also reached through another constant of it (`indirectUses`).

A reading is shown only together with a proof that some predicate meets the reader's specification
(`spec_nonempty% S`, below): otherwise a contradictory specification would make every reading obligation true.

What this does not check: that the reader's specification says what the source means (that is the reading
itself), or that the reader's reading of the statement says as much as the program's.
-/

open Lean Meta Elab Term

namespace Checked.Trust

/-- `stmt` with every occurrence of the constant `d` replaced by `p`. -/
def replaceConst (stmt : Expr) (d : Name) (p : Expr) : Expr :=
  stmt.replace fun e => if e.isConstOf d then some p else none

/-- Does the constant `d` occur in `stmt`? -/
def occursConst (stmt : Expr) (d : Name) : Bool :=
  (stmt.find? fun e => e.isConstOf d).isSome

/-- Is the constant `c` defined in this project (a `Checked` or `Work` module, or the current file)? Library
constants (Mathlib, Lean) cannot mention a project definition, so the search below never enters them. -/
def projectConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (`Checked).isPrefixOf m || (`Work).isPrefixOf m

/-- The constants of `stmt` other than `d` through whose definitions (transitively, through project constants:
values, types, constructors) `d` is reached. A reading replaces only the occurrences of `d` written in the
statement, so it is refused when this list is not empty (adversarial review, run 2026-12-02T1428Z: a statement
`g 1 ∧ d 0` with `g n := d n` had an accepted reading although the full reading `P 1 ∧ P 0` was false). -/
def indirectUses (stmt : Expr) (d : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let direct := (stmt.getUsedConstants.filter fun c => c != d && projectConst env c)
  let mut out : Array Name := #[]
  for c0 in direct do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[c0]
    let mut hit := false
    while !todo.isEmpty && !hit do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let mut es : Array Expr := #[ci.type]
      match ci with
      | .defnInfo v => es := es.push v.value
      | .opaqueInfo v => es := es.push v.value
      | .inductInfo v =>
        for k in v.ctors do
          if let some ki := env.find? k then es := es.push ki.type
      | _ => pure ()
      for e in es do
        for u in e.getUsedConstants do
          if u == d then hit := true
          else if projectConst env u && !seen.contains u then todo := todo.push u
    if hit then out := out.push c0
  return out

/-- The reading obligation of a statement `stmt` (the statement of a proved headline) for the definition `d`
and the reader's specification structure `S` (a constant taking one explicit argument of `d`'s type):
`∀ P, S P → stmt[d := P]`. Refused when `d` does not occur in `stmt` or is also reached through another
constant of `stmt` (`indirectUses`). -/
def readingObligation (stmt : Expr) (d S : Name) : MetaM Expr := do
  if !occursConst stmt d then
    throwError "reading: `{d}` does not occur in the statement"
  let ind ← indirectUses stmt d
  if !ind.isEmpty then
    throwError "reading: `{d}` is also reached through {ind}; only occurrences written in the statement are replaced"
  let dInfo ← getConstInfo d
  if !dInfo.levelParams.isEmpty then
    throwError "reading: `{d}` has universe parameters (not supported)"
  let sInfo ← getConstInfo S
  if !sInfo.levelParams.isEmpty then
    throwError "reading: `{S}` has universe parameters (not supported)"
  withLocalDeclD `P dInfo.type fun p => do
    let sp := mkApp (mkConst S) p
    unless ← isProp sp do throwError "reading: `{S} P` is not a proposition"
    withLocalDeclD `hP sp fun hp => do
      mkForallFVars #[p, hp] (replaceConst stmt d p)

/-- The non-emptiness obligation of a reader's specification structure `S`: `∃ P, S P`. Without it a reading
obligation is worthless: if no predicate meets `S`, `∀ P, S P → …` holds for every statement.
`scripts/trust/Claims.lean` shows a reading only when the theorem `Checked.Trust.Reading.Nonempty.<S without the
prefix Checked.Trust>` states exactly this obligation. -/
def specNonemptyObligation (S : Name) : MetaM Expr := do
  let sInfo ← getConstInfo S
  if !sInfo.levelParams.isEmpty then
    throwError "reading: `{S}` has universe parameters (not supported)"
  let ty ← whnfR sInfo.type
  let .forallE n dom _ _ := ty | throwError "reading: `{S}` takes no argument"
  withLocalDeclD n dom fun p => do
    mkAppM ``Exists #[← mkLambdaFVars #[p] (mkApp (mkConst S) p)]

/-- `spec_nonempty% S`: `∃ P, S P` (see `specNonemptyObligation`). -/
elab "spec_nonempty% " s:ident : term => do
  let sN ← realizeGlobalConstNoOverloadWithInfo s
  specNonemptyObligation sN

/-- `reading% thm, d, S`: the reading obligation of the constant `thm`'s statement for the definition `d`
and the reader's specification `S` (see the module docstring). -/
elab "reading% " t:ident ", " d:ident ", " s:ident : term => do
  let tN ← realizeGlobalConstNoOverloadWithInfo t
  let dN ← realizeGlobalConstNoOverloadWithInfo d
  let sN ← realizeGlobalConstNoOverloadWithInfo s
  readingObligation (← getConstInfo tN).type dN sN

end Checked.Trust
