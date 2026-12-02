import Checked.Trust.NonVacuity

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

The code (`replaceConst`, `occursConst`, `projectConst`, `indirectUses`, `readingObligation`,
`specNonemptyObligation`, the elaborators `reading%`, `spec_nonempty%` and the proof device `reading_iff%`) lives in
`Checked/Trust/NonVacuity.lean`, the one Checked module allowed to define elaborators (StatementDeps, red team K, d01);
this module only documents it.

The obligation is computed from the headline's statement, so it cannot be weakened by whoever proves it:
`scripts/trust/Claims.lean` recomputes `readingObligation` for the headline, the definition and the reader's
structure named by `not_meets_<d>_<R>`, and shows the theorem only if it is a proved theorem (not an assumed constant), uses only
the standard axioms, and its statement is syntactically that obligation. The obligation is refused when `d` does
not occur in the statement, or is also reached through another constant of it (`indirectUses`).

A reading can also be refuted (run 2026-12-02T2228Z, reader A on the cosmographic coefficient,
`Checked/Trust/ReadingA.lean`): the theorem of the same name then states the negation of the same computed
obligation, `¬ reading% thm, d, S`, i.e. some predicate meeting the reader's specification, put in place of `d`, makes
the statement false. The claims page shows it, with the same checks (a theorem, the standard axioms, its statement
syntactically the negation of the computed obligation), as a statement whose meaning the disagreement changes; the
statement as written, with the program's definition, is still the one proved.

A reading is shown only together with a proof that some predicate meets the reader's specification
(`spec_nonempty% S`, below): otherwise a contradictory specification would make every reading obligation true.

What this does not check: that the reader's specification says what the source means (that is the reading
itself), or that the reader's reading of the statement says as much as the program's.
-/

