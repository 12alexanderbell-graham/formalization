# Referee brief: FunctionFieldBSD blind readings (run 2026-12-23T0827Z)

You are a referee. You see ONLY: the source text (the reading brief `runs/2026-12-23T0827Z/O/ffbsd/BRIEF.md`, which
states the claim and the textbook definitions the readers were given) and the three blind readings
(`runs/2026-12-23T0827Z/O/ffbsd/{A,B,C}/reading.lean`, with their comment blocks). Do NOT open any other file of the
repository, any outside library, or the web. You may read Mathlib's sources at `/home/claude/ext/pin/.lake/packages/mathlib`
to check what a Mathlib name means, and you may compile small test files at `/home/claude/ext/pin` (`lake env lean`).

For each reader and each of its three claims (rank, Sha, leading), answer in this exact form, then at most 12 lines
of justification each:
`A rank: FAITHFUL | FAITHFUL WITH GAPS | DEFECT (Translation) | DEFECT (Underspecified) | VACUOUS | FALSE AS STATED`
(and the same for `A sha`, `A leading`, `B rank`, …, `C leading`).

Look in particular for: objects left unpinned or opaque (a universally quantified datum, or an `opaque` predicate,
that does not determine the textbook object: then the claim either says something about the wrong objects, is false as
stated, or cannot be instantiated); hypotheses no real abelian variety satisfies (vacuity); junk values (`Nat.card` of an
infinite type, `finrank` of a non-finitely-generated module, `tprod` of a non-multipliable product, a default branch);
the Frobenius convention (geometric vs arithmetic, H¹ vs V_ℓ); the L-function's variable and where ord and the leading
coefficient are taken; the log q convention of the regulator against the formula used; the local condition of Ш; and
whether the leading-term formula is the textbook one. Then list the disagreements BETWEEN the readers that change
the meaning of a claim, each with which reader you judge right.
Write your answer to `runs/2026-12-23T0827Z/O/ffbsd/referee/REFEREE.md`. No git commands.
