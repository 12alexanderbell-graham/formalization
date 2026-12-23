# Referee brief: TateDivisorsSurface blind readings (run 2026-12-23T0827Z)

You are a referee. You see ONLY: the source text (the reading brief `runs/2026-12-23T0627Z/O/tate/BRIEF.md`, which
states the claim and the textbook definitions the readers were given) and the three blind readings
(`runs/2026-12-23T0627Z/O/tate/{A,B,C}/reading.lean`, with their comment blocks). Do NOT open any other file of the
repository, any outside library, or the web. You may read Mathlib's sources at `/home/claude/ext/pin/.lake/packages/mathlib`
to check what a Mathlib name means, and compile small test files of your own at `/home/claude/ext/pin` (`lake env lean`),
written inside `runs/2026-12-23T0827Z/O/tate/referee/`.

For each reader and each of its two claims (rational, integral), answer in this exact form, then at most 12 lines of
justification each:
`A rational: FAITHFUL | FAITHFUL WITH GAPS | DEFECT (Translation) | DEFECT (Underspecified) | VACUOUS | FALSE AS STATED`
(and the same for `A integral`, `B rational`, …, `C integral`).

Look in particular for: objects left unpinned (a universally quantified datum such as a free Pic, H² or transition map:
then the claim is about the wrong objects or false as stated); extra hypotheses that may fail for real surfaces (e.g.
an exactness assumption added as a hypothesis: the claim is then vacuous where it fails; say whether it holds for
ℓ ≠ char k); degenerate admitted inputs (the empty scheme, ℓ = char k, a non-surface); junk values; whether the
twist, the inverse limit, the Galois action, the invariants and the cycle class map are the textbook ones; small vs big
étale site; "range = invariants" vs "surjective onto invariants". If an issue is decidable by a short Lean check,
write and compile it. Then list the disagreements BETWEEN the readers that change the meaning of a claim, each with
which reader you judge right.
Write your answer to `runs/2026-12-23T0827Z/O/tate/referee/REFEREE.md`. No git commands.
