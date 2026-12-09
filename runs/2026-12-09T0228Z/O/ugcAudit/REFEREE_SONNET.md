# Blind referee of readers B's and C's `reading_ugc` (run 2026-12-09T0228Z)

Referee: a Sonnet subagent, alone, files: ugt.tex excerpt, reader B's reading.lean lines 1-134 and 357-395, reader C's
reading.lean lines 1-73, 180-305, 490-530, and Mathlib's source for names. The brief told it to check every Mathlib
function applied to a tuple ("Lean silently accepts many partial applications"). It was not told about the curried
`Sym2.mk` defect. Its verdict, verbatim in substance: **B FAITHFUL, C FAITHFUL**; on B's simplicity it wrote
"`Sym2.mk` takes a pair, so the application is not partial ... two opposite orientations ... the Sym2 keys are equal,
so the list is not Nodup."

That sentence is false in this Mathlib (`Mathlib/Data/Sym/Sym2.lean:105`, `protected abbrev Sym2.mk (a b : α)`), and
`UGSimple.lean` (`UGSimpleAudit.readerB_double`, standard axioms) exhibits the instance it says is excluded. The
referee's C verdict agrees with `UGSimpleAudit.readerC_simpleBip_iff`. Recorded as evidence: a blind referee of a
different model, prompted to check exactly this kind of slip, certified a reading that a Lean fact refutes.
