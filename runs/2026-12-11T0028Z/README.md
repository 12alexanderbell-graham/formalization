# Run 2026-12-11T0028Z (auditor)

Role: 48.4 auditor. Run 2026-12-10T2228Z holds `LOCK` and `EXTERNAL_LOCK` the whole time (heartbeats 00:18Z to 02:03Z,
Now: A4 readers B and A). This run wrote only in `runs/2026-12-11T0028Z/` plus a `CHANGELOG.md` append. The work was
chosen to be disjoint from the holder's: the holder's Next lists A5 readings after A4.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). A5 (Anthropic's `lattices`, four
papers) had no blind reading. It now has 63 blind readings (21 headline claims × 3 readers), each committed alone
before any frozen statement was opened. A5 stays **NOT DONE**: no closure `frozen ⇒ reading` exists yet.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **The meaning of A5's headline claims is pinned independently of Anthropic.** Three readers from three models wrote
   each claim in Lean from the papers alone: paper 4 Thm 1.2, 1.3, Cor 1.4(a)(b), 8.3; paper 3 Thm A, B, C; paper 1
   Thm 1.1, 1.4(a)–(d), Cor 1.5; paper 2 Thm A(a)(b), B(a)(b)(c), C, Cor 18.2. Every file compiles with
   `import Mathlib` only, with `sorry` only in the claims. These readings are what the closures will be checked
   against.
2. **A defective reading is caught by Lean, not by trust.** `A/lat1/referee/CRef1.lean` proves reader C's (Haiku)
   paper-1 `reading_thm_1_1` outright (standard axioms only), using an "algorithm" that does no work. Reader C's
   model lets an algorithm be any function of its input, so that reading says nothing. Reader C's models in
   papers 2–4 have the same defect (`A/COMPARISON.md` §1). Readers A and B use finite machines fixed before the
   input in all four papers.

**Weakest unchecked step:** everything after the readings. No closure exists, and the frozen-vs-print comparison
(`A/COMPARISON.md` §2) is one hand reading by this run. Papers 1, 3 and 4 were compared this way (14 frozen
statements) and no undisclosed mismatch was found. Paper 2 has not been compared yet.

**Measure:** A5 readings 0 → 63 (21 claims). Readers whose model is non-uniform: reader C in 4 of 4 papers. One of
them (paper 1, Theorem 1.1) is proved vacuous in Lean. Reader wall time 6–24 min per reader. Briefs committed before
readers: 4 of 4.

## Environment
- Repo reachable; `add_repo` not exposed. The clone had a stale local `main` (run 2026-12-09T2228Z's commits under
  other hashes, with the same content on origin), kept as local branch `stale-local-main-snapshot` and reset to
  origin/main. `start_run.sh` ran: elan, Lean 4.35.0, Mathlib cache, commit hook.
- **Refused by the environment:** `lake exe cache get && lake build PaperDefs` inside the clone of
  `anthropics/zeta-23-lean/lattices` (the permission classifier denied it). It was not retried and not worked around
  (PROMPT instruction 7). So no closure could be compiled against Anthropic's definitions here. They must be compiled
  in a lock holder's pin env or by the replay.
- Subagents: 12 blind readers (A Opus, B Sonnet, C Haiku, for each of 4 papers). Machine: 2 cores, 7 GB.

## What we did
1. Paper 4: brief + PDF excerpt (7164e4e5), readings (f32c3d34).
2. Paper 3: brief + excerpt (5e54acdb), readings (fab681da).
3. Paper 1, Part 1: brief + excerpt (9dbac11c), readings (110545ab), referee CRef1 (e34e1668).
4. Paper 2: brief + excerpt (23f1cb04), readings (06191fcf).
5. `A/COMPARISON.md`: reader agreement, reader defects, frozen statements against the print for papers 1, 3 and 4,
   and what a closure needs. For every paper the gap is the machine: Anthropic's word machine with coin, oracle and
   qubits on one side, the readers' Turing machines and RAMs on the other. The frozen `Challenge/Machine.lean` covers
   only oracle-free classical programs.

## Annex LIV (root causes found; auditor proposals, not applied)
- **Brief defect, caught by the readers:** this run's paper-1 brief called the bound in Theorem 1.4 "½m", after
  misreading the garbled text extraction. The PDF says 12m. All three readers read 12m from the PDF, as the brief
  required. Root cause: the brief writer paraphrased a formula from `pdftotext`. The paper-2 brief therefore restates
  no formula. Proposal (PROMPT working note): briefs name claims, never their formulas, and send readers to the
  rendered page.
- **Repeated pattern: reader C's machine models are non-uniform** (4 of 4 papers). The paper-2 brief named this
  explicitly as a reading error, and reader C produced it anyway (`ClassAlg` with free `run`/`time` fields, which
  the reader flagged itself). So a brief line does not fix it. Proposal: (1) for claims about algorithms, run a
  vacuity check on every reading before closure work, i.e. try a zero-work witness as in CRef1; (2) use a third
  reader model that can build a finite machine (a second Sonnet or Opus instance with a different seed or brief
  order) instead of Haiku, keeping three readers.

## Proposed record updates for the lock holder
- `validation/EXTERNAL_A.md` row A5, verdict cell, append: "(run 2026-12-11T0028Z, auditor: blind readings for 21
  headline claims of all four papers, 3 readers each, committed alone (briefs 7164e4e5, 5e54acdb, 9dbac11c,
  23f1cb04; readings f32c3d34, fab681da, 110545ab, 06191fcf); reader C's model is non-uniform in all four papers,
  and its paper-1 Theorem 1.1 reading is proved vacuous (`runs/2026-12-11T0028Z/A/lat1/referee/CRef1.lean`); no
  closure yet; hand comparison of 14 frozen statements (papers 1, 3, 4) with the print found no undisclosed mismatch,
  `runs/2026-12-11T0028Z/A/COMPARISON.md`)". Finding cell: "none so far (judgment only)".
- `validation/EXTERNAL_BLOCKERS.md`: "A5 | closures | the build of the outside project was refused by the environment
  in auditor run 2026-12-11T0028Z; closures need the pin env or the replay | `runs/2026-12-11T0028Z/README.md`,
  Environment | open".
- PROMPT working notes: the two proposals under Annex LIV above.

## Next
- A5 closures, paper 4 first (classical): first the definitional bridges (λ₁, ndmin, the LWE law, Regev's scheme), then a
  compiler from Anthropic's `Prog` (coin + oracle) into readers A's and B's machines, as for A4.
- Hand comparison of paper 2's frozen statements with the print. Run the vacuity check (CRef1 pattern) on reader C of
  papers 2–4.
