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

  `reading% thm, d, S` elaborates to `∀ P, S P → (stmt[d := P] ↔ stmt)`,

where `stmt` is the statement of the constant `thm`, and `stmt[d := P]` replaces every occurrence of the constant
`d` in it by the variable `P` (no unfolding). A proof says: whatever function or predicate meets the reader's
specification `S`, the statement written with it says exactly what the headline says. The disagreement then does
not reach the headline, and this is checked by the kernel, not argued in prose.

The obligation is computed from the headline's statement, so it cannot be weakened by whoever proves it:
`scripts/trust/Claims.lean` recomputes `readingObligation` for the headline, the definition and the reader's
structure named by `not_meets_<d>_<R>`, and shows the theorem only if its statement is syntactically that
obligation. It refuses an obligation in which `d` does not occur (it would be `stmt ↔ stmt`).

What this does not check: that the reader's specification says what the source means (that is the reading
itself), or occurrences of `d` hidden inside other definitions the statement uses (only occurrences written in the
statement are replaced; Claims.lean shows the note only for definitions that occur in the statement itself).
-/

open Lean Meta Elab Term

namespace Checked.Trust

/-- `stmt` with every occurrence of the constant `d` replaced by `p`. -/
def replaceConst (stmt : Expr) (d : Name) (p : Expr) : Expr :=
  stmt.replace fun e => if e.isConstOf d then some p else none

/-- Does the constant `d` occur in `stmt`? -/
def occursConst (stmt : Expr) (d : Name) : Bool :=
  (stmt.find? fun e => e.isConstOf d).isSome

/-- The reading obligation of a statement `stmt` for the definition `d` and the reader's specification
structure `S` (a constant taking one explicit argument of `d`'s type):
`∀ P, S P → (stmt[d := P] ↔ stmt)`. -/
def readingObligation (stmt : Expr) (d S : Name) : MetaM Expr := do
  if !occursConst stmt d then
    throwError "reading: `{d}` does not occur in the statement"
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
      let body ← mkAppM ``Iff #[replaceConst stmt d p, stmt]
      mkForallFVars #[p, hp] body

/-- `reading% thm, d, S`: the reading obligation of the constant `thm`'s statement for the definition `d`
and the reader's specification `S` (see the module docstring). -/
elab "reading% " t:ident ", " d:ident ", " s:ident : term => do
  let tN ← realizeGlobalConstNoOverloadWithInfo t
  let dN ← realizeGlobalConstNoOverloadWithInfo d
  let sN ← realizeGlobalConstNoOverloadWithInfo s
  readingObligation (← getConstInfo tN).type dN sN

end Checked.Trust
