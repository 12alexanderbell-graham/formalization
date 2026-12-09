# Brief: hostile re-audit of sampled target-O DONE verdicts (run 2026-12-09T2228Z, auditor)

Committed before any auditor agent starts. The sample (`sample.txt`) was drawn by seed from the frame stated
there; it is not chosen by looking at the families.

## Question

A target-O **DONE (statement level)** says: every headline claim of the paper that has a frozen Lean statement
was read blind by three readers, each reading was closed in Lean against OpenAI's frozen statement, the proof
replayed under two kernels with standard axioms, and every gap is recorded. How often is such a DONE wrong when
an independent hostile auditor, who did not write any of it, looks for the error? Nobody has measured this.

## What each auditor gets (and only this)

- The family's row in `validation/EXTERNAL_O.md` (verdict text and findings column).
- The family's folder `runs/<run>/O/<family>/`: `sources/` (the excerpt the readers read), `A/ B/ C/reading.lean`,
  `closure/*.lean` (and any bridge files the row names, in other run folders).
- OpenAI's release at the pin 3344da5 in `/home/claude/oai-math`: the frozen challenges
  `lean/ComparatorChallenges/<Name>.lean`, the scope document `lean/docs/NNN.md`, `CONTENTS.md`, and the
  **full manuscript(s)** under `preprints/` (fetch the needed files with
  `git -C /home/claude/oai-math checkout 3344da59991ed94f9ba711217b29c1d760badfa6 -- <path>`).
- Not: any review, forum, blog or commentary on the paper; not other auditors' reports.

## What each auditor must answer (report `runs/2026-12-09T2228Z/audit/<OID>.md`)

1. **Coverage.** List every headline claim of the manuscript (abstract, every numbered Theorem/Corollary of the
   introduction, "in particular" sentences). For each: the closed reading theorem(s) and frozen theorem that
   cover it, or UNCOVERED. For each UNCOVERED claim: is the gap recorded in the row, or disclosed in the scope
   document (quote the sentence)? An UNCOVERED claim recorded nowhere is a **candidate false DONE**.
2. **Fidelity of the closed readings.** Does each closed reading theorem state what the manuscript states?
   Look for: hypotheses the paper does not have; a weaker conclusion; quantifier order; ranges (n ≥ 1 vs n ≥ 0,
   strict vs non-strict); junk values (ℕ subtraction, x/0 = 0, `sSup ∅`, `toReal ∞ = 0`, `limUnder` of a
   divergent sequence, junk derivatives and integrals of non-integrable functions); known Lean traps (curried
   `Sym2.mk`, `∫`/`⨆` swallowing a following `+`/`-`, `⊤` for C^∞, a.e. equality of a curried function,
   encodings or probability spaces as parameters, free predicates). A defect matters most if **all closed
   readings share it** (then nothing in the pipeline compares against the paper). Quote the manuscript line.
3. **Closure.** For each reading theorem the row counts as closed: is there a closure theorem whose type is the
   reading theorem's (`type_of%`), proved without `sorry` and without a hypothesis Prop ("modulo")? Is the
   direction frozen ⇒ reading? List any closed-count the row claims that the files do not support.
4. **Frozen statement.** Vacuity (can its hypotheses hold? is a structure it quantifies over inhabited?), junk
   routes that make it easier than the paper, and whether the row's attack on it covers these.
5. **Record.** Does the row cite the replay evidence (match, standard axioms, nanoda, leanchecker 4/4) for every
   manifest line of the family (`validation/external_replays.txt`)?

For every candidate defect: file and line, the manuscript sentence quoted, why it matters, severity
(**FALSE-DONE**: the verdict is wrong as written; **RECORD**: a misstatement in the row that does not change
the verdict; **MINOR**), and the exact Lean statement whose proof would settle it. Do not compile Lean (two
cores are shared); the orchestrator checks the candidates. Say "none found" plainly where that is the answer.

## Scoring (fixed now)

Per family: CONFIRMED FALSE-DONE (the orchestrator verifies the defect by a Lean fact or by quoting the
manuscript and the files), CONFIRMED RECORD, or CLEAN. The measure is confirmed FALSE-DONE / families audited,
reported whatever it is.
