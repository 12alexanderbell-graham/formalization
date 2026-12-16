# Brief (run 2026-12-16T0627Z): why is this row NOT DONE? (rows whose CI record looks complete)

Work read-only on /home/claude/formalization (write only your own reports; no git commands that change anything).
OpenAI's release is at /home/claude/ext/oai (rev d8a83e95f; the rows below were tested at the 6 October pin
3344da59, available as the worktree /home/claude/ext/oai3344). Write one report per row at
`runs/2026-12-16T0627Z/audit/rows/<ROW>.md`.

Each row of `validation/EXTERNAL_O.md` (table "Running table") says NOT DONE, yet `runs/2026-12-16T0627Z/audit/done_audit.txt`
(the row's block) shows every manifest line of its family PASSED (replay: match, standard axioms, nanoda,
leanchecker) and the family union of CI's Lean coverage gate with no claim STILL OPEN.

The program's DONE rule (`validation/EXTERNAL_CONCLUSIONS.md` section 2, read it): DONE (statement level) needs every
blind reading claim closed from OpenAI's frozen statement on CI, the replay PASSED, and nothing the paper or the index
claims left without a Lean statement unless disclosed... read the exact rule there and apply it, quoting it.

For each row:
1. Quote the row's verdict and finding cells (first 600 characters of each are enough) and list every reason the text
   gives for NOT DONE (a pending replay, an open reading, an index or coverage gap, a blocker line).
2. For each reason, say whether it still holds, with evidence: the CI run ids in the audit block (and
   `validation/EXTERNAL_REPLAY_STATUS.md`), the closure files on the manifest line (`validation/external_replays.txt`),
   the scope document `/home/claude/ext/oai3344/lean/docs/<NNN>.md` (quote it when you say something is disclosed).
3. Index gate: does the scope document or the row's paper claim anything under the Lean link that no reading covers?
   Quote the sentence.
4. Verdict proposal, exactly one: DONE (statement level) / NOT DONE: <the remaining reason> / UNSURE: <what to check>.
Cite only what you read. Be strict: a false DONE is worse than a missed one.
