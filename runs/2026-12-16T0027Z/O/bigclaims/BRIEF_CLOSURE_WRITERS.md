# Closure writers, families 382–385 (run 2026-12-16T0027Z)

The blind readings are committed (`A/reading.lean`, `B/reading.lean`, `C/reading.lean`, modules `Readings.BigA`,
`Readings.BigB`, `Readings.BigC`). OpenAI's frozen statements are in `/home/claude/ext/oai/lean/ComparatorChallenges/`
(rev d8a83e95f). You may now read them and OpenAI's library `/home/claude/ext/oai/lean/OAI/` (read only; never edit
`/home/claude/ext`). Do not edit the readings.

Your job: for each reading claim assigned to you, prove in Lean, for each reader A, B, C:

1. **frozen ⇒ reading** (the frozen statement is at least as strong as the reader's claim), stated as
   `theorem X_closes_A : type_of% @Frozen.name → ReaderBigA.reading_… ` (never retype the frozen statement; take it with
   `type_of%`, or apply the frozen theorem itself). Where the reading needs more than the frozen statement gives (e.g.
   an existence conjunct), add as a hypothesis the exact type of a named theorem of OpenAI's library (copied verbatim
   into a `def … : Prop`, with a comment naming the library theorem, file and line), and say so.
2. **reading ⇒ frozen** where possible (the frozen statement is not stronger than the claim). If a direction is not
   provable without deep mathematics (a zero-free region, a continuation), say exactly what is missing and prove the
   most you can (e.g. the equivalence restricted to the strip).
3. If a reading is false or vacuous as written, prove that in Lean instead and say so.

Write one file per assignment, `runs/2026-12-16T0027Z/O/bigclaims/closure/<Name>.lean`, module `Closure.Big<Name>`,
importing `Mathlib`, `Readings.BigA`, `Readings.BigB`, `Readings.BigC` and the needed `ComparatorChallenges.<X>`
modules only (not `OAI.*`: the library is not built here yet), inside `namespace TargetO.Big<Name>`. No `sorry`, no
`axiom`, no `native_decide`. End the file with `#print axioms` for each theorem.

Compile (two cores are shared; use the lock):
```
cd /home/claude/formalization && PIN=/home/claude/pin flock /tmp/pinlean.lock scripts/external/compile_closure.sh \
  /home/claude/ext/oai/lean /tmp/cl_<Name> Readings.BigA=runs/2026-12-16T0027Z/O/bigclaims/A/reading.lean \
  Readings.BigB=runs/2026-12-16T0027Z/O/bigclaims/B/reading.lean Readings.BigC=runs/2026-12-16T0027Z/O/bigclaims/C/reading.lean \
  <ChallengeName> [...] -- runs/2026-12-16T0027Z/O/bigclaims/closure/<Name>.lean
```
(use Bash timeouts of 600000 ms; the first call compiles the three readings). For faster iteration on one lemma you may
also write a scratch file under /tmp and compile it with `cd /home/claude/pin && lake env lean <file>` (it can import
the oleans in /tmp/cl_<Name> by `LEAN_PATH=/tmp/cl_<Name>:$(lake env printenv LEAN_PATH) lean <file>`).
No git commands. Two strikes on one approach: change approach.

Reply: the file, one line per theorem (direction, reader, proved / not proved and why), the `#print axioms` lines,
and every place a reading and the frozen statement differ in meaning (not only in form).
