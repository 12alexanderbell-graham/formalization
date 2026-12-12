# Brief (run 2026-12-12T0628Z, copied from run 0228Z's with the audit path changed): per-claim adjudication of DONE rows that CI's Lean coverage gate lists as NOT CLOSED

You work read-only on the repository at /home/claude/formalization (do not edit any file except your own report, do
not commit, do not run git commands that change anything). Write your report to
`runs/2026-12-12T0628Z/adjudication/<ROW>.md`, one file per row you are given.

## Background

The program audits OpenAI's 6 October release (github.com/openai/math, pin 3344da59). For each family ("row" O<n>
of `validation/EXTERNAL_O.md`), blind readers wrote Lean statements of the paper's claims (`Readings*.lean` files,
each claim a theorem proved by `sorry`). A claim is CLOSED when a `Closure*` theorem proves it from OpenAI's frozen
statement (the comparator challenge) with no `sorry`. CI's Lean coverage gate (`scripts/external/coverage_check.lean`)
counts closed claims. The audit `runs/2026-12-12T0028Z/audit/DONE_vs_CI.md` found DONE rows whose claims the gate
lists as NOT CLOSED. The program's rule (EXTERNAL_CONCLUSIONS section 2): "a restriction the paper makes quietly ...
or a remark nobody formalized ... is reported as NOT DONE, not certified." A reading that is a READER ERROR (the
reader's statement is false or says more than the paper) does not count against the row, but only if the error is
shown (a Lean theorem refuting it, or the paper's text showing the reader added something the paper does not say).

## Your task, for each row you are given

For every claim listed as STILL OPEN for the row in `runs/2026-12-12T0628Z/audit/done_audit.txt` (the row's block:
its FAMILY line is the union of CI's Lean gate over the family's replay lines; STILL OPEN = closed on no line, not
closed ELSEWHERE, not refuted in Lean; the list is also given in your task message):

1. Find the claim's Lean statement. The manifest `validation/external_replays.txt` (fields separated by `|`; field 8
   lists `Readings.<x>=<path>` and `Closure.<x>=<path>` modules) gives the readings and closure files of each line
   of the family (lines are matched to rows by the challenge name in field 6). Quote the claim's statement.
2. Read the row's text in `validation/EXTERNAL_O.md` (it is long; it records what earlier runs found, newest first)
   and the run folders it cites.
3. Read OpenAI's scope document `/home/claude/ext/oai/lean/docs/<NNN>.md` (number in the row title) and the frozen
   challenge `/home/claude/ext/oai/lean/ComparatorChallenges/<Name>.lean`.
4. Classify the claim, exactly one of:
   - **REFUTED**: a Lean theorem in this repository proves the reading false (give file path and theorem name, and
     quote its statement; say whether a record shows it compiled). Also use REFUTED-TEXT when no Lean refutation
     exists but the paper's own wording shows the reader added a condition or strength the paper does not state
     (quote the reading and say exactly what it adds; the paper text you rely on must be quoted from a file in the
     repository, e.g. a reader's own quote, a run's typeset crop or transcription; say where).
   - **PARTLY-CLOSED**: some conjuncts are closed by a named Closure theorem; then classify the rest below.
   - **DISCLOSED**: the claim (or its unclosed part) has no frozen counterpart and the scope document says so: quote
     the sentence verbatim from the scope document.
   - **UNDISCLOSED**: no frozen counterpart and the scope document is silent.
   - **CLOSABLE**: you believe the claim follows from the frozen statement(s) (plus Mathlib, or OpenAI's library if
     the row says it is available) by an argument you can sketch: give the sketch (5-15 lines) and an estimate of
     the Lean size. Be honest: if the derivation needs a theory not in Mathlib, it is not CLOSABLE.
   - **CLOSED-ELSEWHERE**: a closure proving it exists in the repository but is on no manifest line (give the path).
5. Give the row's verdict under the rule: DONE (statement level) only if every NOT CLOSED claim is REFUTED or
   REFUTED-TEXT; else "NOT DONE: the remaining gap is the disclosed one" if every remaining claim is DISCLOSED; else
   NOT DONE (name the UNDISCLOSED claims; flag CLOSABLE ones as next work).

Report format: a table `| claim | class | evidence (file:theorem, or verbatim quote with file) |`, then the verdict
line, then at most 10 lines of notes. Cite only what you read; if you could not find or read something, say so.
Do not use the web. Do not paraphrase a scope document when you claim it discloses something: quote it.
